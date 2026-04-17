# Grind + Custom Equivalence Relations Experiment

> [!WARNING]
> This code is slop. I generated it as a proof-of-concept, and I'm publishing it to share with my collaborators, but I make no claims about its quality.

Two-phase experiment on the `grindtest` branch.
- **Phase 1**: How far can `@[grind]` annotations get us today?
- **Phase 2**: Can we extend grind's CC via `SolverExtension` for custom relations?

---

# Phase 1: Annotating OFE.lean and CMRA.lean

## Result

All 37 calc-step RHS in CMRA.lean replaced with `by grind`:
- **24 hint-free** (`by grind`)
- **13 with hints** (`by grind [lemma]` or `by have := ...; grind`)

The project builds clean on the `grindtest` branch.

## Annotations Added to OFE.lean (7)

```lean
@[simp, refl, grind] theorem Dist.rfl : x ≡{n}≡ x
@[grind ←] theorem Dist.of_eq : x = y → x ≡{n}≡ y
@[simp, refl, grind] theorem Equiv.rfl : x ≡ x
@[grind ←] theorem Equiv.dist : x ≡ y → x ≡{n}≡ y
@[grind ←] theorem Equiv.of_eq : x = y → x ≡ y
@[simp, grind] theorem some_eqv_some : (some x ≡ some y) ↔ x ≡ y
@[simp, grind] theorem some_dist_some : (some x ≡{n}≡ some y) ↔ x ≡{n}≡ y
```

## Annotations Added to CMRA.lean (14, including 6 new symmetric variants)

```lean
-- Congruence (backward: decompose goal into subgoal on one operand)
@[grind ←] theorem Equiv.op_r : y ≡ z → x • y ≡ x • z
@[grind ←] theorem Dist.op_r  : y ≡{n}≡ z → x • y ≡{n}≡ x • z
@[grind ←] theorem Equiv.op_l : x ≡ y → x • z ≡ y • z
@[grind ←] theorem Dist.op_l  : x ≡{n}≡ y → x • z ≡{n}≡ y • z

-- Algebraic laws (e-matching: both directions needed since grind can't .symm)
@[grind] theorem op_commN   : x • y ≡{n}≡ y • x
@[grind] theorem op_comm    : x • y ≡ y • x             -- NEW
@[grind] theorem op_assocN  : x • (y • z) ≡{n}≡ (x • y) • z
@[grind] theorem op_assoc   : x • (y • z) ≡ (x • y) • z   -- NEW
@[grind] theorem op_assocN' : (x • y) • z ≡{n}≡ x • (y • z)  -- NEW
@[grind] theorem op_assoc'  : (x • y) • z ≡ x • (y • z)      -- NEW

-- Unit laws (both directions)
@[grind] theorem unit_left_id_dist  : unit • x ≡{n}≡ x
@[grind] theorem unit_left_id_dist' : x ≡{n}≡ unit • x         -- NEW
@[grind] theorem unit_right_id      : x • unit ≡ x
@[grind] theorem unit_right_id'     : x ≡ x • unit              -- NEW
@[grind] theorem unit_right_id_dist : x • unit ≡{n}≡ x
@[grind] theorem unit_right_id_dist' : x ≡{n}≡ x • unit        -- NEW
```

## What Works and What Doesn't for Custom Relations

| Mode | Mechanism | Works for `≡`/`≡{n}≡`? | Evidence |
|---|---|---|---|
| `@[grind]` | E-matching against goal terms | **Yes** | `op_assocN`, `op_comm` etc. fire when goal LHS matches |
| `@[grind ←]` | Backward reasoning from conclusion | **Yes** | `Equiv.op_r`, `Dist.of_eq` decompose goals |
| `@[grind →]` | Forward-chaining from hypotheses | **No** | Silently registers but never fires. Tested with standalone files |
| `@[grind =]` | LHS of equality as trigger | **No** | "conclusion must be an equality" — custom relations aren't `Eq` |

### Why `@[grind →]` Fails

Grind's forward reasoning matches hypothesis patterns against the e-graph, but
the CC only propagates `Eq`. A hypothesis `h : x ≡ y` is internalized as a Prop
node but its *content* (the relationship between x and y) is invisible to CC.
The e-graph knows `h` exists but can't extract `x` and `y` from it.

### Why Symmetric Variants Are Needed

Grind's e-matching matches goal terms against lemma LHS **syntactically** (modulo
CC for `Eq`). It cannot apply `.symm` to an e-matched result. So if the goal is
`(x • y) • z ≡{n}≡ x • (y • z)` and only `op_assocN` (LHS: `x • (y • z)`) is
registered, grind won't find it. We need the explicit reverse `op_assocN'`.

## Hints That Couldn't Be Eliminated

13 calc steps require hints. Common patterns:

1. **Lemma with specific hypothesis** — e.g., `pcore_op_left e` where `e` is
   a specific `pcore x = some cx` proof. Grind can't guess which hypothesis to
   use.
   ```lean
   _ ≡ x := by grind [pcore_op_left e]
   ```

2. **Bridging `Eq` to `Dist`** — when a hypothesis is `pcore x = some a` (an
   `Eq`) and the goal needs `pcore x ≡{n}≡ some a` (a `Dist`), grind can't
   cross the boundary automatically:
   ```lean
   _ ≡{n}≡ some a := by have := Dist.of_eq (n := n) ex; grind
   ```
   Note: `(n := n)` is required because Lean can't infer the `n` parameter.

3. **Universe-polymorphic grind parameters** — `Option.some.inj` is universe
   polymorphic and can't be passed directly as `grind [Option.some.inj hcx]`:
   ```lean
   _ ≡{n}≡ some w := by have := Dist.of_eq (n := n) (Option.some.inj hcx).symm; grind
   ```

---

# Phase 2: Solver Extension for Custom CC

## Goal

Extend grind's CC via `SolverExtension` so it propagates custom relations,
eliminating the 13 hints and enabling grind to chain through `≡`/`≡{n}≡`.

## Background: Why Grind Doesn't Work Out of the Box

Grind's congruence closure (CC) operates exclusively on `Eq` and `HEq`. Custom
relations like `OFE.Equiv` (`≡`) and `OFE.Dist n` (`≡{n}≡`) are opaque
propositions to the CC. Per the [Lean 4.16.0 release
notes](https://lean-lang.org/doc/reference/latest/releases/v4.16.0/):

> A custom congruence rule for equality in grind was added that takes into
> account that `Eq` is a symmetric relation. In the future, support for
> arbitrary symmetric relations will be added.

This means:
- `@[grind →]` (forward-chaining from hypotheses) **silently does nothing** for
  custom relation lemmas
- `@[grind]` and `@[grind ←]` work via e-matching/backward reasoning but can't
  chain through hypotheses
- Grind can't derive `x ≡ z` from `x ≡ y` and `y ≡ z`

## Key Discovery: `SolverExtension` Is Usable from User Code

Despite being documented as an internal API, `registerSolverExtension` is a
**public** function and callable from user `initialize` blocks without modifying
Lean. The only requirement is that registration happens during initialization
(enforced by `unless (← initializing)`), which `initialize` satisfies.

**Critical**: the extension must be defined in an **imported** module. Single-file
tests with `lake env lean` don't work because the solver is already initialized
before the user code runs.

### Proof that it works

```lean
-- GrindTest/Ext.lean
initialize ofeExt : SolverExtension Unit ← do
  let ext ← registerSolverExtension (return ())
  ext.setMethods
    (internalize := fun e _parent? => do
      throwError "[OFE-ext] internalize was called!")
  return ext
```
```lean
-- GrindTest/Use.lean (separate file, imports Ext)
example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by grind
-- ERROR: [OFE-ext] internalize was called!
```

## Key Lean Metaprogramming API

All in `Lean.Meta.Tactic.Grind` namespace (source: `src/Lean/Meta/Tactic/Grind/`).

### Registration (Types.lean)

```
registerSolverExtension (mkInitial : IO σ) : IO (SolverExtension σ)
SolverExtension.setMethods (ext : SolverExtension σ)
    (internalize : Expr → Option Expr → GoalM Unit)  -- called for every term
    (newEq       : Expr → Expr → GoalM Unit)         -- two marked terms merged
    (newDiseq    : Expr → Expr → GoalM Unit)         -- disequality detected
    (check       : GoalM Bool)                        -- expensive sat check
    (action      : Action)                            -- custom action
    ...
```

### Marking and Querying (Types.lean)

```
SolverExtension.markTerm (ext) (e : Expr) : GoalM Unit
  -- Register `e` with this solver. When two marked terms merge, `newEq` fires.

SolverExtension.getState (ext) : GoalM σ
SolverExtension.modifyState (ext) (f : σ → σ) : GoalM Unit

isEqv (a b : Expr) : GoalM Bool       -- are a, b in same CC equivalence class?
isEqTrue (e : Expr) : GoalM Bool      -- is e in the True equivalence class?
getRoot (e : Expr) : GoalM Expr        -- CC representative
```

### Pushing Facts (Types.lean)

```
pushEq (lhs rhs proof : Expr) : GoalM Unit      -- assert lhs = rhs
pushEqTrue (a proof : Expr) : GoalM Unit         -- assert a = True
pushEqFalse (a proof : Expr) : GoalM Unit        -- assert a = False
```

`proof` must be a valid Lean proof term of the stated equality.

### Proof Reconstruction (Proof.lean)

```
mkEqProof (a b : Expr) : GoalM Expr   -- extract proof of a = b from CC
```

### Expression Inspection

```
e.isAppOfArity ``MyDecl 4   -- is e an application of MyDecl with 4 args?
e.getAppArgs                 -- get all arguments as Array Expr
```

## Dispatch Flow

1. Every term entering the e-graph calls `Solvers.internalize e parent?`, which
   iterates **all** registered solver extensions (Types.lean:1861)
2. `newEq` fires only for terms marked via `ext.markTerm`. The marking is stored
   per-ENode in `sTerms : SolverTerms` (a sorted linked list of solver
   id/term pairs). When two roots merge, their `sTerms` lists are zipped and
   `newEq` is called for matching solver ids (Types.lean:1968-1989)
3. `check` is called during the main solving loop as an expensive fallback
4. `action` participates in the action queue (combined via `Action.andAlso`)

## What Has Been Confirmed

| Claim | Evidence |
|---|---|
| `registerSolverExtension` compiles from user code | Two-file Lake project builds |
| `internalize` callback fires | `throwError` in internalize caused build failure with our message |
| `newEq` callback fires | `throwError` in newEq caused build failure with `[OFE] newEq called: b = a` |
| `markTerm` causes `newEq` dispatch | newEq fired after markTerm on both endpoints of tracked relation |
| `getState`/`modifyState` work | Confirmed tracked count = 1 after fix |
| `pushEqTrue` closes a goal | `example (a b : Nat) (h : a = b) : a ~~~ b := by grind` passes |
| `mkEqProof` works in newEq | Used to extract `a = b` proof from CC |
| `mkAppM` works in GoalM | Used to build `MyEquiv.of_eq` and `eq_true` proof terms |

## Working POC

Located at `.repair/grindtest/`. Two bugs were fixed:

1. **Type mismatch**: `registerSolverExtension (return ())` infers `σ = Unit`.
   Fix: `registerSolverExtension (return ({} : OFEState))`.

2. **Ordering bug**: `markTerm` can trigger `newEq` *immediately* during
   `internalize` (if the marked terms are already in the same CC class). So
   `modifyState` to track the proposition must happen *before* `markTerm`.
   ```lean
   -- WRONG: newEq fires with tracked=0
   ext.markTerm x; ext.markTerm y; ext.modifyState (track prop)
   -- RIGHT: newEq fires with tracked=1
   ext.modifyState (track prop); ext.markTerm x; ext.markTerm y
   ```

### Passing Tests

```lean
example (a b : Nat) (h : a = b) : a ~~~ b := by grind          -- Eq → custom
example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a ~~~ c     -- Eq-trans
example (a b : Nat) (h : a = b) : b ~~~ a := by grind          -- Eq-symm
example (a : Nat) : a ~~~ a := by grind                         -- refl
```

### Transitivity Now Works

By marking the proposition itself AND `True` with `ext.markTerm`, `newEq` fires
when a proposition merges with `True` (i.e., when grind asserts a hypothesis).
The propagation then does a BFS through known-true relations to find chains.

All 13 tests pass:
```lean
-- Basic Eq → custom
example (a b : Nat) (h : a = b) : a ~~~ b := by grind
-- Eq transitivity
example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a ~~~ c := by grind
-- Symmetry
example (a b : Nat) (h : a = b) : b ~~~ a := by grind
-- Reflexivity
example (a : Nat) : a ~~~ a := by grind
-- Custom relation transitivity
example (a b c : Nat) (h1 : a ~~~ b) (h2 : b ~~~ c) : a ~~~ c := by grind
-- Custom symmetry from hypothesis
example (a b : Nat) (h : a ~~~ b) : b ~~~ a := by grind
-- Mixed: Eq + custom
example (a b c : Nat) (h1 : a = b) (h2 : b ~~~ c) : a ~~~ c := by grind
example (a b c : Nat) (h1 : a ~~~ b) (h2 : b = c) : a ~~~ c := by grind
-- Three-step chain
example (a b c d : Nat) (h1 : a ~~~ b) (h2 : b ~~~ c) (h3 : c ~~~ d)
    : a ~~~ d := by grind
-- Reversed order, reverse chain, symm+trans
example (a b c : Nat) (h2 : b ~~~ c) (h1 : a ~~~ b) : a ~~~ c := by grind
example (a b c d : Nat) (h1 : a ~~~ b) (h2 : b ~~~ c) (h3 : c ~~~ d)
    : d ~~~ a := by grind
example (a b c : Nat) (h1 : b ~~~ a) (h2 : b ~~~ c) : a ~~~ c := by grind
```

### Key Implementation Details

1. **`markTerm` on proposition + `True`**: in `internalize`, mark `e` (the prop)
   and `(← getTrueExpr)`. When grind asserts `h : x ~~~ y` (pushing
   `(x ~~~ y) = True`), the merge triggers `newEq`.

2. **`orientProof`**: given a true relation `r.x ~~~ r.y` and target endpoints
   `a`, `b`, produces proof of `a ~~~ b` using `symm` and Eq-bridging (`of_eq`).

3. **BFS chain search**: `findChainProof` does BFS from `tx` through all true
   relations (depth limit 10), building transitive proofs via `MyEquiv.trans`.
   When an endpoint becomes CC-equal to `ty`, bridges the last step.

### Congruence Through NonExpansive Now Works

When the goal is `f x ~~~ f y`, the extension decomposes `f x` and `f y` into
head + args, checks if the differing args are `~~~`-related, and synthesizes the
`MyNonExpansive` instance to build the proof. Works for both unary and binary:

```lean
variable (f : Nat → Nat) [MyNonExpansive f]
example (a b : Nat) (h : a ~~~ b) : f a ~~~ f b := by grind
example (a b c : Nat) (h1 : a ~~~ b) (h2 : b ~~~ c) : f a ~~~ f c := by grind

variable (g : Nat → Nat → Nat) [MyNonExpansive₂ g]
example (a b c d : Nat) (h1 : a ~~~ b) (h2 : c ~~~ d) : g a c ~~~ g b d := by grind
example (a b x : Nat) (h : a ~~~ b) : g x a ~~~ g x b := by grind
```

Key implementation: `mkAppOptM ``MyNonExpansive.ne #[..., some f, ..., some argProof]`
where `f` is provided explicitly so Lean can synthesize the instance.

### 17 Tests Passing

All tests in `.repair/grindtest/GrindTest/Use.lean`:
- 4 basic (Eq→custom, Eq-trans, symmetry, refl)
- 4 custom relation (trans, symm, mixed Eq+custom both ways)
- 3 advanced chains (3-step, reversed order, reversed chain)
- 2 edge cases (symm+trans, hypothesis order)
- 4 congruence (NonExpansive unary, unary+trans, NonExpansive₂, one-arg-equal)

### Final Test Suite: 139 Tests Across 4 Files

After extensive adversarial testing, 139 `by grind` examples pass across:

- **Use.lean** (52): basic transitivity, symmetry, mixed Eq+custom, chains,
  congruence (unary/binary/nested/composed), interaction with grind's core
  reasoning (case splits, conjunction unpacking, arithmetic normalization,
  modus ponens, if/then/else reduction, Bool case splits)
- **Stress.lean** (32): diamond graphs, complete graphs, redundant hypotheses,
  self-loops, long chains (8–10 hops), let bindings, literal arithmetic,
  multiple types (Nat, Int, Option Nat), many distractor relations
- **Break.lean** (23): hash collision resistance, misleading BFS paths, constant
  args, named NonExpansive functions (`myId`, `natToBool`), cross-type reasoning
  (Nat + Int in same goal), lambda/beta reduction, contradiction from
  `h : a ~~~ b` + `¬(b ~~~ a)`, deeply nested trans proofs, many-tracked-
  relation performance
- **Adversarial.lean** (32): **non-Eq equivalence** (`Nat × Nat` with
  `equiv a b := a.1 = b.1`), NonExpansive on coarse equiv, composed
  NonExpansive functions, NonExpansive₂ on coarse equiv, star topology,
  cycle detection, nested conjunctions/disjunctions, classical logic

### Known Limitations

Five confirmed limitations, each documented with a commented-out failing test:

#### 1. BFS depth limit = 10

A chain of 11 or more hops exceeds the BFS depth limit in `findChainProof`.

```lean
-- FAILS: 11 hops exceeds depth limit
example (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ : Nat)
    (h1 : x₀ ~~~ x₁) ... (h11 : x₁₀ ~~~ x₁₁) :
    x₀ ~~~ x₁₁ := by grind
```

**Location**: `Break.lean`. **Tunable**: change `[:10]` in `findChainProof`.

#### 2. Congruence depth limit = 3

Recursive congruence decomposition (`findEquivProof` ↔ `tryCongruenceRec`) has
a default depth of 3. `f(f(f(f(a))))` needs depth 4.

```lean
-- FAILS: depth 4 congruence
example (a b : Nat) (h : a ~~~ b) :
    f (f (f (f a))) ~~~ f (f (f (f b))) := by grind
```

**Location**: `Break.lean`. **Tunable**: change `depth : Nat := 3` in
`findEquivProof`.

#### 3. Case-split + congruence: no re-propagation

After grind case-splits (e.g., on a disjunction), the extension derives new
equiv facts in each branch. But targets already scanned before the split
(like `f a ~~~ f c`) are not re-checked for congruence. The target was
marked as "not yet proven" during the initial propagation pass, and the
new equiv fact `a ~~~ c` (derived after the split) doesn't trigger a
re-scan of existing targets.

```lean
-- FAILS: f a ~~~ f c needs a ~~~ c, which is only available after case split
example (a b c : Nat) (h : a = b ∨ a = c) (h2 : b ~~~ c) :
    f a ~~~ f c := by grind

-- WORKS: same without congruence
example (a b c : Nat) (h : a = b ∨ a = c) (h2 : b ~~~ c) :
    a ~~~ c := by grind
```

**Location**: `Use.lean`, `Adversarial.lean`. **Fix**: would require the
extension to re-scan all unproven targets after each `newEq`, or to
propagate congruence eagerly when new equiv facts are pushed.

#### 4. Underlying Prop opacity

When grind unfolds `MyEquiv.equiv` to the underlying relation (e.g.,
`a.1 = b.1` for the coarse `Nat × Nat` instance), the extension loses
track. It only detects and tracks `MyEquiv.equiv` applications, not their
unfolded Prop bodies.

```lean
instance : MyEquiv (Nat × Nat) where equiv a b := a.1 = b.1; ...

-- FAILS: h is `a.1 = b.1`, not `MyEquiv.equiv _ _ a b`
example (a b : Nat × Nat) (h : a.1 = b.1) : a ~~~ b := by grind

-- WORKS: h is `MyEquiv.equiv _ _ a b`
example (a b : Nat × Nat) (h : a ~~~ b) : a ~~~ b := by grind
```

**Location**: `Adversarial.lean`. **Impact**: low for Iris, where `≡` is
the primary interface and hypotheses are always stated using it.

#### 5. No backward congruence (injectivity)

The extension propagates forward: `a ~~~ b` + `f` NonExpansive → `f a ~~~ f b`.
It cannot go backward: `f a ~~~ f b` + `f` injective → `a ~~~ b`.

```lean
-- FAILS: can't invert congruence
example (f : Nat → Nat) [MyNonExpansive f]
    (hinj : Function.Injective f) (h : f a ~~~ f b) : a ~~~ b := by grind
```

**Location**: `Break.lean`. **Impact**: low — backward congruence is rare
in Iris proofs.

### What Remains

- Integration with actual OFE/CMRA: the POC uses a toy `MyEquiv`/`MyNonExpansive`
  class. Need to adapt for `OFE.Dist n` and `OFE.Equiv` with their actual
  structure and constructors (different arities, universe polymorphism, the `n`
  parameter in `Dist`).

## Lean Metaprogramming Pitfalls Discovered

1. **`initialize` swallows all errors silently.** If the IO action throws, the
   declaration gets a default value and no diagnostic is emitted. This means
   type mismatches, failed guards, and runtime errors during initialization are
   **invisible**. Always test with `throwError` in a two-file setup to confirm
   code actually runs.

2. **Single-file `lake env lean` tests don't work for solver extensions.** The
   extension must be in an imported module. In a single file, grind's solver
   dispatch is already compiled before the user's `initialize` runs.

3. **`dbg_trace` and `IO.eprintln` produce no visible output** from `initialize`
   blocks when run via `lake env lean`. Use `throwError` in a two-file setup
   to confirm execution.

4. **`registerSolverExtension (return ())` infers `σ = Unit`**, regardless of
   the declared type of the `initialize` binding. The `SolverExtension` is
   parameterized by its state type, and the mismatch is only caught if you
   access state fields (triggering `PUnit is not a structure`). Use
   `registerSolverExtension (return ({} : MyState))` explicitly.

5. **`markTerm` can trigger `newEq` synchronously during `internalize`**. If the
   marked term is already equivalent to another marked term, `newEq` fires
   immediately. Any state you need in `newEq` must be set *before* `markTerm`.

## File Locations

- Grind source: `~/.elan/toolchains/leanprover--lean4---v4.28.0/src/lean/Lean/Meta/Tactic/Grind/`
- Key files: `Types.lean` (data structures + API), `Core.lean` (merge),
  `Internalize.lean` (term interning), `Proof.lean` (proof reconstruction)
- AC solver (best template): `.../Grind/AC/` — uses same `SolverExtension` pattern
- POC: `.repair/grindtest/GrindTest/{Ext,Use}.lean`

## Architecture for OFE Extension (Planned)

```
internalize:
  - Detect Dist n x y and Equiv x y propositions
  - Track (relation, n, x, y, prop_expr) in state BEFORE markTerm
  - markTerm x, markTerm y

newEq(a, b):
  - For each tracked R x y:
    if isEqv x y and not isEqTrue prop:
      push (R x y) = True with proof (R.of_eq (mkEqProof x y))
  - For congruence: if R x y is known true and f is NonExpansive:
    push (R (f x) (f y)) = True

Future:
  - Track custom equiv classes (shadow union-find for ≡ and ≡{n}≡)
  - Propagate transitivity: R x y ∧ R y z → R x z
  - Propagate congruence through NonExpansive/Proper morphisms
```
