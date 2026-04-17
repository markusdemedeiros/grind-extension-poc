import Lean.Meta.Tactic.Grind

/-!
# Grind Solver Extension for Custom Equivalence Relations

This file demonstrates how to extend Lean 4's `grind` tactic to reason about
a user-defined equivalence relation `~~~` (standing in for Iris's `≡` / `≡{n}≡`).

## Problem

Grind's congruence closure (CC) only tracks `Eq` and `HEq`. A custom relation
like `x ~~~ y` is opaque to CC — grind sees it as an arbitrary `Prop`, never
extracting or propagating the relationship between `x` and `y`.

## Solution

Register a `SolverExtension` that:
1. **Detects** `x ~~~ y` propositions as they enter the e-graph (`internalize`)
2. **Reacts** when marked terms merge in the CC (`newEq`)
3. **Pushes** derived facts back into the CC via `pushEqTrue`

Three propagation rules:
- **Eq→Equiv**: if `x =_CC y`, then `x ~~~ y` (via `MyEquiv.of_eq`)
- **Transitivity**: if `x ~~~ y` and `y ~~~ z` are both true, then `x ~~~ z`
- **Congruence**: if `x ~~~ y` and `f` has `MyNonExpansive`, then `f x ~~~ f y`

## Key API (all in `Lean.Meta.Tactic.Grind`)

- `registerSolverExtension` — register a new theory solver (must run in `initialize`)
- `SolverExtension.setMethods` — set callbacks: `internalize`, `newEq`, etc.
- `SolverExtension.markTerm` — mark a term for merge notifications
- `isEqv` / `isEqTrue` — query the CC
- `mkEqProof` — extract an equality proof from the CC
- `pushEqTrue` — assert `(prop) = True` into the CC

## Important Gotchas

1. The extension **must be in an imported module** — single-file tests don't work.
2. `initialize` **silently swallows errors** — use `throwError` to debug.
3. `registerSolverExtension (return ())` infers `σ = Unit` — provide the state
   type explicitly: `registerSolverExtension (return ({} : MyState))`.
4. `markTerm` can trigger `newEq` **immediately** — set up state before marking.
-/

open Lean Meta Tactic Grind

/-! ## User-facing declarations (stand-ins for OFE) -/

class MyEquiv (α : Type) where
  equiv : α → α → Prop
  refl : ∀ x, equiv x x
  symm : ∀ {x y : α}, equiv x y → equiv y x
  trans : ∀ {x y z : α}, equiv x y → equiv y z → equiv x z
  of_eq : ∀ {x y : α}, x = y → equiv x y

notation:50 x " ~~~ " y => MyEquiv.equiv x y

class MyNonExpansive {α : Type} {β : Type} [MyEquiv α] [MyEquiv β]
    (f : α → β) : Prop where
  ne : ∀ ⦃x y⦄, (x ~~~ y) → (f x ~~~ f y)

class MyNonExpansive₂ {α : Type} {β : Type} {γ : Type}
    [MyEquiv α] [MyEquiv β] [MyEquiv γ] (f : α → β → γ) : Prop where
  ne : ∀ ⦃x₁ x₂⦄, (x₁ ~~~ x₂) → ∀ ⦃y₁ y₂⦄, (y₁ ~~~ y₂) → (f x₁ y₁ ~~~ f x₂ y₂)

/-! ## Solver extension state -/

/-- A tracked `x ~~~ y` proposition in the e-graph. -/
structure TrackedRel where
  prop : Expr  -- the proposition `MyEquiv.equiv _ _ x y`
  x : Expr     -- left endpoint
  y : Expr     -- right endpoint
  deriving Inhabited

/-- State maintained by our solver extension across each grind goal. -/
structure EquivState where
  tracked : Array TrackedRel := #[]
  deriving Inhabited

/-! ## Proof construction helpers

These build Lean proof terms (of type `Expr`) for the kernel to check.
Every fact we push into the CC must come with a valid proof.
-/

/-- Extract a proof of `p` from the fact that `p = True` in the CC. -/
private def mkProofFromTrue (p : Expr) : GoalM Expr := do
  -- mkEqTrueProof : Expr → GoalM Expr  (proof of `p = True` from CC)
  -- of_eq_true     : p = True → p       (Lean core lemma)
  let h ← mkEqTrueProof p
  return mkApp2 (mkConst ``of_eq_true) p h

/-- Given a proof of `a ~~~ b`, produce a proof of `a' ~~~ b`
    where `a'` and `a` are equal in the CC. No-op if `a' == a`. -/
private def bridgeLeft (proof : Expr) (a a' : Expr) : GoalM Expr := do
  if a == a' then return proof
  if !(← isEqv a a') then return proof
  let eqProof ← mkEqProof a' a            -- a' = a from CC
  let bridge ← mkAppM ``MyEquiv.of_eq #[eqProof]  -- a' ~~~ a
  mkAppM ``MyEquiv.trans #[bridge, proof]           -- a' ~~~ b

/-- Given a proof of `a ~~~ b`, produce a proof of `a ~~~ b'`
    where `b'` and `b` are equal in the CC. No-op if `b' == b`. -/
private def bridgeRight (proof : Expr) (b b' : Expr) : GoalM Expr := do
  if b == b' then return proof
  if !(← isEqv b b') then return proof
  let eqProof ← mkEqProof b b'            -- b = b' from CC
  let bridge ← mkAppM ``MyEquiv.of_eq #[eqProof]  -- b ~~~ b'
  mkAppM ``MyEquiv.trans #[proof, bridge]           -- a ~~~ b'

/-- Given a true tracked relation `rel`, build a proof of `a ~~~ b`
    by orienting and bridging through CC equality.

    `rel` provides `rel.x ~~~ rel.y` (or reversed via `symm`).
    `a` and `b` must be CC-equal to the appropriate endpoints. -/
private def orientProof (rel : TrackedRel) (a b : Expr) :
    GoalM (Option Expr) := do
  let proof ← mkProofFromTrue rel.prop
  if (← isEqv rel.x a) && (← isEqv rel.y b) then
    -- Forward: rel.x ~~~ rel.y, bridge to a ~~~ b
    let p ← bridgeLeft proof rel.x a
    return some (← bridgeRight p rel.y b)
  else if (← isEqv rel.x b) && (← isEqv rel.y a) then
    -- Reverse: symm gives rel.y ~~~ rel.x, bridge to a ~~~ b
    let s ← mkAppM ``MyEquiv.symm #[proof]
    let p ← bridgeLeft s rel.y a
    return some (← bridgeRight p rel.x b)
  else
    return none

/-! ## Transitivity: BFS through known-true relations -/

/-- Find a proof of `src ~~~ dst` by BFS through true tracked relations.
    At each step, extends the chain with `MyEquiv.trans`.
    Returns `none` if no path exists (within depth limit). -/
private def findChainProof (state : EquivState) (src dst : Expr) :
    GoalM (Option Expr) := do
  let trueRels ← state.tracked.filterM fun r => isEqTrue r.prop
  -- BFS state: (current endpoint, proof of `src ~~~ current`)
  let initProof ← mkAppM ``MyEquiv.refl #[src]
  let mut visited : Std.HashSet UInt64 := {}
  visited := visited.insert (hash src)
  let mut frontier : Array (Expr × Expr) := #[(src, initProof)]
  for _ in [:10] do  -- depth limit
    if frontier.isEmpty then break
    let mut nextFrontier : Array (Expr × Expr) := #[]
    for (cur, curProof) in frontier do
      -- Check if we've reached the destination
      if (← isEqv cur dst) then
        return some (← bridgeRight curProof cur dst)
      -- Expand: try each true relation as a step
      for r in trueRels do
        for (fromEnd, toEnd) in #[(r.x, r.y), (r.y, r.x)] do
          if (← isEqv fromEnd cur) then
            let k := hash toEnd
            unless visited.contains k do
              visited := visited.insert k
              if let some stepProof ← orientProof r cur toEnd then
                let chainProof ← mkAppM ``MyEquiv.trans #[curProof, stepProof]
                nextFrontier := nextFrontier.push (toEnd, chainProof)
    frontier := nextFrontier
  -- Final check on remaining frontier
  for (cur, curProof) in frontier do
    if (← isEqv cur dst) then
      return some (← bridgeRight curProof cur dst)
  return none

/-! ## Congruence: decompose function applications -/

mutual

/-- Try to prove `a ~~~ b` from CC equality, tracked relations, or congruence.
    `depth` bounds recursive congruence decomposition. -/
private partial def findEquivProof (state : EquivState) (a b : Expr)
    (depth : Nat := 3) : GoalM (Option Expr) := do
  -- 1. CC equality
  if (← isEqv a b) then
    let eqP ← mkEqProof a b
    return some (← mkAppM ``MyEquiv.of_eq #[eqP])
  -- 2. Transitivity chain through tracked relations
  if let some proof ← findChainProof state a b then
    return some proof
  -- 3. Recursive congruence decomposition
  if depth > 0 then
    tryCongruenceRec state a b depth
  else
    return none

/-- Try to derive `tx ~~~ ty` by congruence through NonExpansive functions.

    Decomposes `tx = f a₁ ... aₙ` and `ty = f b₁ ... bₙ`:
    - If only the last arg differs and `f` is `MyNonExpansive`: use `ne`
    - If the last two args differ and `f` is `MyNonExpansive₂`: use `ne`

    Calls `findEquivProof` recursively (with decremented depth) for sub-args,
    enabling nested congruence like `f (f a) ~~~ f (f b)`. -/
private partial def tryCongruenceRec (state : EquivState) (tx ty : Expr)
    (depth : Nat) : GoalM (Option Expr) := do
  unless tx.isApp && ty.isApp do return none
  let argsTx := tx.getAppArgs
  let argsTy := ty.getAppArgs
  unless argsTx.size == argsTy.size do return none
  unless (← isDefEq tx.getAppFn ty.getAppFn) do return none
  let n := argsTx.size
  let prefixEq (upTo : Nat) : MetaM Bool := do
    for i in [:upTo] do
      unless (← isDefEq argsTx[i]! argsTy[i]!) do return false
    return true
  -- Try NonExpansive (last arg differs, rest equal)
  if n ≥ 1 && (← prefixEq (n - 1)) then
    let a := argsTx[n - 1]!
    let b := argsTy[n - 1]!
    if let some argProof ← findEquivProof state a b (depth - 1) then
      let f := mkAppN tx.getAppFn (argsTx[:n - 1])
      try
        let proof ← mkAppOptM ``MyNonExpansive.ne
          #[none, none, none, none, some f, none, none, none, some argProof]
        return some proof
      catch _ => pure ()
  -- Try NonExpansive₂ (last two args differ, rest equal)
  if n ≥ 2 && (← prefixEq (n - 2)) then
    let a₁ := argsTx[n - 2]!; let b₁ := argsTy[n - 2]!
    let a₂ := argsTx[n - 1]!; let b₂ := argsTy[n - 1]!
    if let (some p1, some p2) ←
        Prod.mk <$> findEquivProof state a₁ b₁ (depth - 1)
          <*> findEquivProof state a₂ b₂ (depth - 1) then
      let f := mkAppN tx.getAppFn (argsTx[:n - 2])
      try
        let proof ← mkAppOptM ``MyNonExpansive₂.ne
          #[none, none, none, none, none, none, some f, none,
            none, none, some p1, none, none, some p2]
        return some proof
      catch _ => pure ()
  return none

end

/-! ## Main propagation loop -/

/-- Called whenever two marked terms merge in the CC.
    Scans all tracked `x ~~~ y` propositions and tries to derive any
    that aren't yet known to be `True`. -/
private def propagate (ext : SolverExtension EquivState) : GoalM Unit := do
  if (← isInconsistent) then return ()
  -- Phase 1: Eq-equality → custom equiv
  -- If grind's CC already proved x = y, we can derive x ~~~ y.
  for rel in (← ext.getState).tracked do
    if (← isInconsistent) then return ()
    if (← isEqv rel.x rel.y) && !(← isEqTrue rel.prop) then
      let eqProof ← mkEqProof rel.x rel.y
      let relProof ← mkAppM ``MyEquiv.of_eq #[eqProof]
      pushEqTrue rel.prop (← mkAppM ``eq_true #[relProof])
  -- Phase 2: Transitivity + Congruence
  -- For remaining unproved goals, try chaining through known-true relations,
  -- decomposing through NonExpansive functions, or both recursively.
  let state ← ext.getState
  for target in state.tracked do
    if (← isInconsistent) then return ()
    if (← isEqTrue target.prop) then continue
    if let some proof ← findEquivProof state target.x target.y then
      pushEqTrue target.prop (← mkAppM ``eq_true #[proof])

/-! ## Extension registration -/

/-- Register the solver extension at initialization time.
    This runs once when the module is imported. -/
initialize equivExt : SolverExtension EquivState ← do
  let ext ← registerSolverExtension (return ({} : EquivState))
  ext.setMethods
    (internalize := fun e _parent? => do
      -- Detect MyEquiv.equiv applications entering the e-graph.
      -- MyEquiv.equiv has 4 args: (α : Type) (inst : MyEquiv α) (x y : α)
      if e.isAppOfArity ``MyEquiv.equiv 4 then
        let args := e.getAppArgs
        let x := args[2]!
        let y := args[3]!
        -- IMPORTANT: track before marking. markTerm can trigger newEq
        -- synchronously if the terms are already CC-equal.
        ext.modifyState fun s =>
          { s with tracked := s.tracked.push { prop := e, x, y } }
        -- Mark endpoints: triggers newEq when x and y merge (via Eq).
        ext.markTerm x
        ext.markTerm y
        -- Mark the proposition and True: triggers newEq when the proposition
        -- is asserted (i.e., merges with True in the CC).
        ext.markTerm e
        ext.markTerm (← getTrueExpr)
      return ())
    -- newEq is called whenever two of our marked terms merge.
    -- We don't inspect the specific pair — just re-scan everything.
    (newEq := fun _ _ => propagate ext)
  return ext
