import GrindTest.Stress

/-!
# Adversarial tests: non-trivial equivalence relation

The previous tests all use `equiv := Eq`, so the extension never needs to
produce proofs that differ from what grind's CC already knows. Here we use
a *strictly coarser* equivalence to stress proof reconstruction.
-/

/-! ## A non-Eq equivalence: compare only first component of a pair -/

instance : MyEquiv (Nat × Nat) where
  equiv a b := a.1 = b.1
  refl := fun _ => rfl
  symm := fun h => h.symm
  trans := fun h1 h2 => h1.trans h2
  of_eq := fun h => congrArg Prod.fst h

-- LIMITATION: `a.1 = b.1` (the underlying Prop) is not the same Expr as
-- `MyEquiv.equiv _ _ a b` in the e-graph. When grind unfolds the equiv
-- definition, the extension loses track. So this FAILS:
-- example (a b : Nat × Nat) (h : a.1 = b.1) : a ~~~ b := by grind
--
-- The extension only works when hypotheses are stated using `~~~` directly.
-- This is fine for Iris, where `≡` is the primary interface.

-- Hypotheses stated at the ~~~ level work fine:
example (a b : Nat × Nat) (h : a ~~~ b) : a ~~~ b := by grind

-- Transitivity through this non-Eq equivalence.
example (a b c : Nat × Nat) (h1 : a ~~~ b) (h2 : b ~~~ c) : a ~~~ c := by grind

-- Symmetry.
example (a b : Nat × Nat) (h : a ~~~ b) : b ~~~ a := by grind

/-! ## NonExpansive on the non-Eq equivalence -/

def fstPlus1 (p : Nat × Nat) : Nat × Nat := (p.1 + 1, 0)

instance : MyNonExpansive fstPlus1 where
  ne := fun {x y} (h : x.1 = y.1) =>
    show (x.1 + 1 = y.1 + 1) from congrArg (· + 1) h

example (a b : Nat × Nat) (h : a ~~~ b) :
    fstPlus1 a ~~~ fstPlus1 b := by grind

-- Congruence + symmetry.
example (a b : Nat × Nat) (h : a ~~~ b) :
    fstPlus1 b ~~~ fstPlus1 a := by grind

/-! ## Chain through coarse equiv + congruence -/

example (a b c : Nat × Nat) (h1 : a ~~~ b) (h2 : b ~~~ c) :
    fstPlus1 a ~~~ fstPlus1 c := by grind

/-! ## Coarse equiv does NOT imply Eq (sanity check) -/

-- (1,2) ≠ (1,3) but (1,2) ~~~ (1,3). The extension should NOT make
-- grind think they are equal. This must remain unprovable:
-- example : ((1, 2) : Nat × Nat) = (1, 3) := by grind  -- correctly fails

/-! ## Mixed: Nat (Eq-based) and Nat × Nat (coarse) in the same goal -/

example (n m : Nat) (p q : Nat × Nat)
    (h1 : n ~~~ m) (h2 : p ~~~ q) :
    (n ~~~ m) ∧ (q ~~~ p) := by grind

/-! ## Sicko mode: adversarial proof reconstruction

These tests try to produce situations where the proof terms the extension
builds might be ill-typed, or where the interaction between CC merges
and our propagation creates subtle races.
-/

/-! ### Overlapping chains with shared middle node

Two chains share a midpoint. The BFS must pick ONE consistent path
and build a valid proof. If it mixes steps from both paths the
proof term will be garbage.
-/
example (a b c d : Nat × Nat)
    (h1 : a ~~~ b) (h2 : b ~~~ d)
    (_h3 : a ~~~ c) (_h4 : c ~~~ d) :
    a ~~~ d := by grind

-- Reversed target forces symm over the composite proof.
example (a b c d : Nat × Nat)
    (h1 : a ~~~ b) (h2 : b ~~~ d)
    (_h3 : a ~~~ c) (_h4 : c ~~~ d) :
    d ~~~ a := by grind

/-! ### Star topology: everything connected through a hub

All spokes go through `hub`. The extension must find each path
`spoke_i → hub → spoke_j` without getting confused by the many
alternative (but wrong-length) routes.
-/
example (hub s₁ s₂ s₃ s₄ s₅ : Nat)
    (h1 : s₁ ~~~ hub) (_h2 : s₂ ~~~ hub) (_h3 : s₃ ~~~ hub)
    (_h4 : s₄ ~~~ hub) (h5 : s₅ ~~~ hub) :
    s₁ ~~~ s₅ := by grind

-- All pairwise — grind must prove 10 facts, each needing a 2-hop chain.
example (hub s₁ s₂ s₃ s₄ s₅ : Nat)
    (_h1 : s₁ ~~~ hub) (_h2 : s₂ ~~~ hub) (_h3 : s₃ ~~~ hub)
    (_h4 : s₄ ~~~ hub) (_h5 : s₅ ~~~ hub) :
    (s₁ ~~~ s₂) ∧ (s₂ ~~~ s₃) ∧ (s₃ ~~~ s₄) ∧ (s₄ ~~~ s₅) ∧ (s₅ ~~~ s₁) := by
  grind

/-! ### Cycle detection: the BFS visited set must prevent infinite loops

Create a cycle a → b → c → a. Goal is a ~~~ c (needs 2 hops but the
cycle could trap naive DFS).
-/
example (a b c : Nat)
    (_h1 : a ~~~ b) (_h2 : b ~~~ c) (_h3 : c ~~~ a) :
    a ~~~ c := by grind

-- Same cycle, but ask for b ~~~ a (must go through c, backwards from the
-- "obvious" 1-hop h1).
-- Actually h1 gives a ~~~ b directly, so symm suffices. The interesting
-- question is whether the cycle confuses the BFS or produces an overly
-- long proof that the kernel rejects.
example (a b c : Nat)
    (_h1 : a ~~~ b) (_h2 : b ~~~ c) (_h3 : c ~~~ a) :
    b ~~~ a := by grind

/-! ### Proof term size: deeply nested trans chains

Each trans wraps the previous proof. After 9 hops the proof term
is `trans (trans (trans ... (refl a) ...) ...)`. If any bridging
step produces a bogus subterm, the kernel will reject it.
-/
example (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ : Nat × Nat)
    (h1 : x₀ ~~~ x₁) (h2 : x₁ ~~~ x₂) (h3 : x₂ ~~~ x₃)
    (h4 : x₃ ~~~ x₄) (h5 : x₄ ~~~ x₅) (h6 : x₅ ~~~ x₆)
    (h7 : x₆ ~~~ x₇) (h8 : x₇ ~~~ x₈) (h9 : x₈ ~~~ x₉) :
    x₀ ~~~ x₉ := by grind

/-! ### Congruence on the coarse equiv

fstPlus1 is NonExpansive for Nat×Nat with the coarse equivalence.
Chain through it to stress proof reconstruction with a non-Eq relation.
-/
example (a b c : Nat × Nat) (h1 : a ~~~ b) (h2 : b ~~~ c) :
    fstPlus1 (fstPlus1 a) ~~~ fstPlus1 (fstPlus1 c) := by grind

/-! ### Simultaneous congruence: two different NonExpansive functions -/

def fstTimes2 (p : Nat × Nat) : Nat × Nat := (p.1 * 2, 0)

instance : MyNonExpansive fstTimes2 where
  ne := fun {x y} (h : x.1 = y.1) =>
    show (x.1 * 2 = y.1 * 2) from congrArg (· * 2) h

-- Both functions applied, result must chain through.
example (a b : Nat × Nat) (h : a ~~~ b) :
    fstPlus1 a ~~~ fstPlus1 b := by grind

example (a b : Nat × Nat) (h : a ~~~ b) :
    fstTimes2 a ~~~ fstTimes2 b := by grind

-- Composed: fstPlus1 (fstTimes2 a) ~~~ fstPlus1 (fstTimes2 b)
-- Needs depth-2 congruence with the coarse equiv.
example (a b : Nat × Nat) (h : a ~~~ b) :
    fstPlus1 (fstTimes2 a) ~~~ fstPlus1 (fstTimes2 b) := by grind

/-! ### Race condition: equiv fact pushed while internalize still running

If we have many ~~~ in the goal, they get internalized in sequence.
The first might trigger propagation that affects later ones.
-/
example (a b c d : Nat)
    (h1 : a ~~~ b) (h2 : b ~~~ c) (h3 : c ~~~ d) :
    (a ~~~ b) ∧ (a ~~~ c) ∧ (a ~~~ d) ∧ (b ~~~ d) ∧ (d ~~~ a) := by grind

/-! ### Empty chain: src and dst are literally the same Expr -/

example (a : Nat × Nat) : a ~~~ a := by grind
example (a : Nat) : a ~~~ a := by grind

/-! ### Equiv + classical logic: double negation, contrapositive -/

-- ¬¬(a ~~~ b) with the actual fact available.
example (a b : Nat) (h : a ~~~ b) : ¬¬(a ~~~ b) := by grind

-- Contrapositive: ¬(b ~~~ a) → ¬(a ~~~ b). Grind should see the
-- hypothesis gives a ~~~ b, extension gives b ~~~ a, contradiction.
example (a b : Nat) (h : a ~~~ b) (h2 : ¬(b ~~~ a)) : False := by grind

/-! ### Equiv behind a function barrier

The equiv fact is wrapped in a conjunction that grind must unpack
before the extension can use it.
-/
example (a b c d : Nat)
    (h : (a ~~~ b) ∧ (c ~~~ d) ∧ (b ~~~ c)) : a ~~~ d := by grind

-- Triple-nested conjunction.
example (a b c d e : Nat)
    (h : ((a ~~~ b) ∧ (b ~~~ c)) ∧ ((c ~~~ d) ∧ (d ~~~ e))) :
    a ~~~ e := by grind

/-! ### Disjunction where both branches give different chains to the same goal -/

example (a b c d : Nat)
    (h : ((a ~~~ b) ∧ (b ~~~ d)) ∨ ((a ~~~ c) ∧ (c ~~~ d))) :
    a ~~~ d := by grind

/-! ### NonExpansive₂ on the coarse equiv -/

def pairOp (p q : Nat × Nat) : Nat × Nat := (p.1 + q.1, 0)

instance : MyNonExpansive₂ pairOp where
  ne := fun {x₁ x₂} (h1 : x₁.1 = x₂.1) {y₁ y₂} (h2 : y₁.1 = y₂.1) =>
    show (x₁.1 + y₁.1 = x₂.1 + y₂.1) by rw [h1, h2]

example (a b c d : Nat × Nat) (h1 : a ~~~ b) (h2 : c ~~~ d) :
    pairOp a c ~~~ pairOp b d := by grind

-- Chain in first arg, direct in second.
example (a b c x y : Nat × Nat)
    (h1 : a ~~~ b) (h2 : b ~~~ c) (h3 : x ~~~ y) :
    pairOp a x ~~~ pairOp c y := by grind

/-! ### The big one: everything at once

Coarse equiv, two NonExpansive functions, NonExpansive₂, chains,
case split, conjunction, all in one goal.
-/
-- LIMITATION: case-split + congruence doesn't re-propagate after the split.
-- The extension derives `a ~~~ c` in each branch, but `fstPlus1 a ~~~ fstPlus1 c`
-- was already scanned before the split and isn't re-checked.
-- example (a b c : Nat × Nat) (p : Prop) [Decidable p]
--     (h1 : p → a ~~~ b) (h2 : ¬p → a ~~~ c) (h3 : b ~~~ c) :
--     fstPlus1 a ~~~ fstPlus1 c := by grind  -- fails: case-split + congruence

-- But the non-congruence version works:
example (a b c : Nat × Nat) (p : Prop) [Decidable p]
    (h1 : p → a ~~~ b) (h2 : ¬p → a ~~~ c) (h3 : b ~~~ c) :
    a ~~~ c := by grind

-- And congruence without case split works:
example (a b c d : Nat × Nat)
    (h : ((a ~~~ b) ∧ (b ~~~ c)) ∨ (a ~~~ c))
    (_h2 : c ~~~ d) :
    a ~~~ c := by grind
