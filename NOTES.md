# Implementation Notes: Grind Solver Extension POC

Notes for future me. This is the stuff that isn't obvious from reading the code
or the README, organized by what I'd need to know to resume work or port this
to real OFE/CMRA types.

---

## How the whole thing actually works

The extension has two callbacks: `internalize` and `newEq`. That's it.

**`internalize`** fires for every Expr entering grind's e-graph. We pattern-match
on `MyEquiv.equiv` applications (arity 4: α, inst, x, y). When we find one, we:
1. Record it in our state array (`tracked`)
2. Mark the endpoints `x` and `y` — so we get notified when grind merges them
3. Mark the proposition itself and `True` — so we get notified when grind
   asserts the proposition (which merges it with `True` in the CC)

**`newEq`** fires when any two of our marked terms merge. We don't look at
*which* pair merged — we just re-scan everything. This is O(n²) but n is small.
The scan has two phases:
- Phase 1: for each tracked `x ~~~ y` where `x =_CC y` but the prop isn't
  yet true, push it as true via `of_eq`
- Phase 2: for each tracked prop that's still unproven, try `findEquivProof`
  which does BFS + recursive congruence

The key insight: **we don't maintain our own union-find**. We piggyback on
grind's CC by pushing `(prop) = True` facts, which is the CC's way of
asserting propositions. The CC then handles all the bookkeeping.

## Proof term construction: the hard part

Every fact we push must come with a kernel-checkable proof term. This means
building `Expr` values that have the right type. The tricky bits:

### Bridging

When the BFS finds that `rel.x ~~~ rel.y` is true and we need `a ~~~ b`
where `a =_CC rel.x` and `b =_CC rel.y`, we can't just return the proof
of `rel.x ~~~ rel.y` — it has the wrong type. We need:

```
bridgeLeft:  (rel.x ~~~ rel.y) → (a ~~~ rel.y)   via  trans (of_eq (a = rel.x)) ...
bridgeRight: (a ~~~ rel.y) → (a ~~~ b)            via  trans ... (of_eq (rel.y = b))
```

`mkEqProof` extracts the equality proof from grind's CC. Then `mkAppM` builds
the composition. The order matters: `bridgeLeft` takes proof of `a ~~~ b` and
replaces `a` with `a'`, so the Eq proof must go `a' = a` (not `a = a'`).

### Congruence proof terms

For `NonExpansive.ne`, Lean can't infer `f` from just the argument proof.
The type of `ne` is `⦃x y⦄ → (x ~~~ y) → (f x ~~~ f y)` but `f`, `α`, `β`
are all implicit. We use `mkAppOptM` to provide `f` explicitly:

```lean
mkAppOptM ``MyNonExpansive.ne
  #[none, none, none, none, some f, none, none, none, some argProof]
```

The `none`s are: α, β, MyEquiv α, MyEquiv β (all inferred from f), then f
(explicit), then the NonExpansive instance (synthesized), then x, y (inferred
from argProof), then the proof.

For `NonExpansive₂.ne` it's even worse — 14 positional args. I figured out
the positions by looking at `#check @MyNonExpansive₂.ne` and counting.

### Why `mkAppOptM` not `mkAppM`

`mkAppM` only works when Lean can infer everything from the explicit args.
For `NonExpansive.ne`, giving just the argProof doesn't determine `f` (there
could be many functions). `mkAppOptM` lets us supply specific positional args
and leave the rest for inference.

## The BFS

`findChainProof` does breadth-first search from `src` through true tracked
relations. At each node it carries a proof term of `src ~~~ current`. When
it reaches a node CC-equal to `dst`, it bridges the final step.

**Visited set uses `hash : Expr → UInt64`**. This is technically unsound
(hash collisions could skip valid paths), but in practice Expr hashes are
diverse enough. We tested with 12+ variables and many relations without
hitting a collision. If this ever becomes a problem, switch to an `ExprSet`
or use `Expr.equal` checks.

**Depth limit is 10 iterations of BFS**. Each iteration expands one layer.
A chain of 10 hops works; 11 fails. This is hardcoded in `[:10]`.

## The mutual recursion

`findEquivProof` and `tryCongruenceRec` are mutually recursive:
- `findEquivProof` tries CC equality, then BFS chain, then congruence
- `tryCongruenceRec` decomposes function applications and calls back into
  `findEquivProof` with `depth - 1`

The depth parameter (default 3) prevents infinite recursion and bounds the
cost. Depth 3 handles `f(f(f(a)))` but not `f(f(f(f(a))))`.

Both are `partial` because Lean can't prove termination through the `GoalM`
monad. The `mutual`/`end` block is required for forward references.

## What I learned about grind internals

### The e-graph and CC

Grind maintains an e-graph (equivalence graph) where nodes are `Expr`s and
edges are equalities. `isEqv a b` checks if `a` and `b` are in the same
equivalence class. `mkEqProof a b` extracts a proof of `a = b` from the
path in the e-graph.

Propositions are tracked via `isEqTrue` — a proposition is "true" when it's
in the same equivalence class as the `True` constant.

### How `pushEqTrue` works

`pushEqTrue prop proof` asserts `prop = True` into the CC with the given
proof. This can trigger cascading merges (and thus more `newEq` callbacks).
The `isInconsistent` check at the top of `propagate` is essential — once
the CC finds a contradiction, further operations can panic.

### The `getTrueExpr` trick

To detect when a hypothesis is asserted, we mark both the proposition `e`
and `True`. When grind asserts `h : a ~~~ b`, it pushes `(a ~~~ b) = True`
into the CC, which merges our two marked terms. Without marking `True`,
we'd only get notified when endpoints merge (i.e., when grind derives
`a = b` via its own reasoning).

### `initialize` blocks

`initialize foo : T ← action` runs during module loading. If `action`
throws, `foo` gets a default value and **no error is reported**. This is
the most frustrating debugging experience in Lean metaprogramming. The
only reliable way to confirm your code runs is to `throwError` from a
two-file setup (the error shows up as a build failure in the importing file).

## Known limitations and how to fix them

### 1. Case-split + congruence (the biggest one)

When grind case-splits (e.g., on `a = b ∨ a = c`), it creates sub-goals.
In each sub-goal, new equalities become available. Our `newEq` fires and
`propagate` runs. But consider:

- Before the split: `f a ~~~ f c` is tracked but unproven
- After the split (branch `a = b`): `a =_CC b`, and `b ~~~ c` is true
- `propagate` runs: Phase 1 doesn't help (f a and f c aren't CC-equal).
  Phase 2 calls `findEquivProof(f a, f c)` which tries congruence:
  it needs `a ~~~ c`, which needs BFS: `a →(=_CC b) → b →(b ~~~ c) → c`.
  **This should work!** But it doesn't.

I think the issue is timing: when `newEq` fires for the `a = b` merge,
the `b ~~~ c` relation might not yet be in the True class in this sub-goal.
Or there's something about how grind's case-split creates a fresh goal state
that our extension doesn't fully interact with.

**To fix**: Need to investigate grind's case-split machinery more carefully.
Possibly need to hook into `check` (the expensive saturation callback)
rather than `newEq`, or implement an `action` that runs after each round.

### 2. Underlying Prop opacity

When grind unfolds `MyEquiv.equiv α inst x y` to the underlying definition
(e.g., `x.1 = y.1`), the `MyEquiv.equiv` application might not appear in
the e-graph at all. Our `internalize` only triggers on the un-unfolded form.

**To fix for OFE**: This is probably fine because `OFE.Dist` and `OFE.Equiv`
are structures/classes, and Lean typically doesn't unfold class projections
in the e-graph. But need to verify.

### 3. Depth limits

Both BFS (10) and congruence (3) have hardcoded limits. For OFE/CMRA proofs,
10 hops should be plenty (most calc blocks are 2-4 steps). Congruence depth
3 handles `f(g(h(x)))` which is also plenty.

If needed, could make these configurable via `set_option`.

## Porting to real OFE types

### What changes

1. **Detection**: instead of `MyEquiv.equiv` (arity 4), detect:
   - `OFE.Dist` — probably arity 5: `(α : Type) (inst : OFE α) (n : Nat) (x y : α)`
   - `OFE.Equiv` — probably arity 4: `(α : Type) (inst : OFE α) (x y : α)`
   Need to check exact arities with `#check @OFE.Dist`.

2. **Proof terms**: replace `MyEquiv.refl/symm/trans/of_eq` with the actual
   OFE lemma names. Should be straightforward.

3. **NonExpansive**: replace `MyNonExpansive.ne` with `NonExpansive.ne` (or
   whatever the real name is). Same `mkAppOptM` pattern but positions may differ.

4. **The `n` parameter**: `Dist n` has a step index. Two facts `x ≡{n}≡ y`
   and `y ≡{m}≡ z` can only be chained if `n = m`. The BFS needs to either:
   - Only chain relations with the same `n` (check via `isDefEq` on the n args)
   - Or use `Dist.mono` to weaken: if `n ≤ m` then `x ≡{m}≡ y → x ≡{n}≡ y`

5. **Two relations**: Need to track both `Dist` and `Equiv` simultaneously.
   Could use a single `EquivState` with two arrays, or two separate extensions.
   Single extension is simpler since they share proof infrastructure.

### What stays the same

- The overall architecture (internalize → track → mark → newEq → propagate)
- BFS chain search
- Proof bridging (`bridgeLeft`/`bridgeRight`)
- Congruence decomposition (`tryCongruenceRec`)
- The `mutual` recursion pattern
- The `markTerm` ordering invariant (track before mark)

## File inventory

```
grind-extension-poc/
├── README.md           — Full experiment writeup, Phase 1 + Phase 2 results,
│                         API reference, pitfalls, limitations
├── NOTES.md            — This file (implementation notes for future me)
├── lakefile.lean       — `lean_lib «GrindTest»`, autoImplicit false
├── lean-toolchain      — leanprover/lean4:v4.28.0
├── lake-manifest.json  — empty deps
├── GrindTest.lean      — root import (all 5 modules)
└── GrindTest/
    ├── Ext.lean        — THE implementation (~290 lines)
    │                     MyEquiv/MyNonExpansive classes, state, proof helpers,
    │                     BFS, congruence, propagate, initialize
    ├── Use.lean        — 52 tests: basic functionality + grind interaction
    │                     (case splits, arithmetic, conjunction, ite)
    ├── Stress.lean     — 32 tests: diamonds, stars, long chains, multiple
    │                     types, composed functions, let bindings, literals
    ├── Break.lean      — 23 tests: targeted breakage attempts
    │                     (hash collisions, dead-end paths, cross-type,
    │                     lambda, contradiction, deep nesting)
    └── Adversarial.lean — 32 tests: non-Eq equivalence (Nat×Nat with
                           coarse equiv), NonExpansive₂ on coarse equiv,
                           cycles, star all-pairs, nested ∧/∨, classical logic
```

Total: 139 passing `by grind` examples, 0 warnings.

## Things I wish I'd known at the start

1. **Start with two files immediately.** Don't waste time with single-file
   `lake env lean` tests — solver extensions can't work that way.

2. **Use `throwError` as printf-debugging.** It's the only reliable way to
   confirm code in `initialize` actually executes.

3. **Read the AC solver source first.** It's in `Grind/AC/` and is the best
   template for how a real solver extension works. I discovered this late.

4. **`mkAppOptM` is your friend.** Whenever `mkAppM` fails with "can't infer",
   switch to `mkAppOptM` and provide the ambiguous argument explicitly.

5. **The kernel checks everything.** You can't build a wrong proof term and
   have it silently pass — the kernel will reject it. This is actually great
   for debugging: if the build succeeds, the proofs are correct.

6. **`isInconsistent` checks are mandatory.** After any `pushEqTrue`, the CC
   might become inconsistent. Always check before doing more work, or you'll
   get panics from `mkEqProof` on a dead goal.

7. **Don't inspect `newEq` arguments.** The two Exprs passed to `newEq` tell
   you which specific marked terms merged, but it's much simpler to just
   re-scan everything. The cost is negligible for our use case.
