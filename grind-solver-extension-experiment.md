# Grind + Custom Equivalence Relations Experiment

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

```
-- GrindTest/Ext.lean
initialize ofeExt : SolverExtension Unit ← do
  let ext ← registerSolverExtension (return ())
  ext.setMethods
    (internalize := fun e _parent? => do
      throwError "[OFE-ext] internalize was called!")
  return ext
```
```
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
| `registerSolverExtension` compiles from user code | `lake env lean` single-file: no errors |
| `internalize` callback fires | Two-file test: `throwError` in internalize caused build failure with our message |
| `newEq` callback fires | Early test (σ=Unit, no state access): `trace[grind.debug]` output showed `[OFE-ext] newEq: b = a` |
| `markTerm` causes `newEq` dispatch | Same early test — `newEq` fired after `markTerm` on both endpoints |
| `trace[grind.debug]` works in callbacks | Confirmed in the Unit-state version; failed to appear in the OFEState version (likely because that version never registered successfully) |

| Claim | NOT confirmed |
|---|---|
| `pushEqTrue` closes a goal | Never succeeded — likely due to the σ=Unit bug |
| `mkEqProof` works in newEq | Never reached successfully with correct state type |
| `mkAppM` works in GoalM | Not tested in isolation |
| `check` callback fires | Never compiled with correct types |

## Current POC State

The POC has a known type mismatch bug (see Open Issue below). The code below
shows the intended design but has **not successfully closed a goal**.

```lean
-- GrindTest/Ext.lean
import Lean.Meta.Tactic.Grind
open Lean Meta Tactic Grind

class MyEquiv (α : Type) where
  equiv : α → α → Prop
  refl : ∀ x, equiv x x
  of_eq : ∀ {x y : α}, x = y → equiv x y

notation:50 x " ~~~ " y => MyEquiv.equiv x y

structure OFEState where
  tracked : Array Expr := #[]
  deriving Inhabited

initialize ofeExt : SolverExtension OFEState ← do
  let ext ← registerSolverExtension (return {})
  ext.setMethods
    (internalize := fun e _parent? => do
      if e.isAppOfArity ``MyEquiv.equiv 4 then
        let args := e.getAppArgs
        ext.markTerm args[2]!
        ext.markTerm args[3]!
        ext.modifyState fun s => { s with tracked := s.tracked.push e }
      return ())
    (newEq := fun _ _ => do
      let state ← ext.getState
      for prop in state.tracked do
        if prop.isAppOfArity ``MyEquiv.equiv 4 then
          let args := prop.getAppArgs
          let x := args[2]!
          let y := args[3]!
          if (← isEqv x y) then
            unless (← isEqTrue prop) do
              let eqProof ← mkEqProof x y
              let relProof ← mkAppM ``MyEquiv.of_eq #[eqProof]
              let eqTrueProof ← mkAppM ``eq_true #[relProof]
              pushEqTrue prop eqTrueProof
      return ())
  return ext
```

### Open Issue: The POC Has a Known Bug

The `pushEqTrue` call doesn't close the goal. Grind shows:
```
[eqc] False propositions
  [prop] a ~~~ b
[eqc] Equivalence classes
  [eqc] {a, b}
```

**Root cause (likely)**: the `initialize` block has a type mismatch:
```lean
initialize ofeExt : SolverExtension OFEState ← do
  let ext ← registerSolverExtension (return ())  -- σ = Unit, NOT OFEState!
```
`registerSolverExtension (return ())` produces `SolverExtension Unit`. The
declared type `SolverExtension OFEState` doesn't match. Lean's `initialize`
**swallows errors silently**, so this likely causes the entire registration to
fail at runtime without any diagnostic. This was confirmed when adding a `check`
callback that accessed `state.tracked` — the compiler then caught it:
`PUnit is not a structure`.

**Fix**: `registerSolverExtension (return {} : IO OFEState)` or
`registerSolverExtension (return ({} : OFEState))`.

This fix has **not yet been tested**.

## Lean Metaprogramming Pitfalls Discovered

1. **`initialize` swallows all errors silently.** If the IO action throws, the
   declaration gets a default value and no diagnostic is emitted. This means
   type mismatches, failed guards, and runtime errors during initialization are
   **invisible**. Always test with `throwError` or `panic!` in a two-file setup
   to confirm code actually runs.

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

## File Locations

- Grind source: `~/.elan/toolchains/leanprover--lean4---v4.28.0/src/lean/Lean/Meta/Tactic/Grind/`
- Key files: `Types.lean` (data structures + API), `Core.lean` (merge),
  `Internalize.lean` (term interning), `Proof.lean` (proof reconstruction)
- AC solver (best template): `.../Grind/AC/` — uses same `SolverExtension` pattern
- POC: `/tmp/grindtest/GrindTest/{Ext,Use}.lean`

## Architecture for OFE Extension (Planned)

```
internalize:
  - Detect Dist n x y and Equiv x y propositions
  - markTerm x, markTerm y
  - Track (relation, n, x, y, prop_expr) in state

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
