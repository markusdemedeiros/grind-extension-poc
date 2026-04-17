import GrindTest.Use

/-!
# Stress tests: trying to break the solver extension

These tests target edge cases, potential hash collisions, diamond graphs,
higher-order scenarios, and performance corners.

Imports `GrindTest.Use` which provides `MyEquiv Nat` and `MyEquiv (Option Nat)`.
-/

instance : MyEquiv Int where
  equiv := Eq
  refl := fun _ => rfl
  symm := fun h => h.symm
  trans := fun h1 h2 => h1.trans h2
  of_eq := fun h => h

/-! ## Diamond-shaped dependency graph -/

-- a ~~~ b, a ~~~ c, b ~~~ d, c ~~~ d: two paths to the same conclusion.
-- BFS should find one without issue.
example (a b c d : Nat)
    (h1 : a ~~~ b) (_h2 : a ~~~ c) (h3 : b ~~~ d) (_h4 : c ~~~ d) :
    a ~~~ d := by grind

-- Same but target is the join point approached from both sides.
example (a b c d : Nat)
    (h1 : a ~~~ b) (_h2 : a ~~~ c) (h3 : b ~~~ d) (_h4 : c ~~~ d) :
    d ~~~ a := by grind

/-! ## All variables equivalent (complete graph) -/

example (a b c d : Nat)
    (_h1 : a ~~~ b) (_h2 : a ~~~ c) (h3 : a ~~~ d)
    (_h4 : b ~~~ c) (_h5 : b ~~~ d) (_h6 : c ~~~ d) :
    d ~~~ a := by grind

/-! ## Redundant hypotheses: same fact stated multiple times -/

example (a b : Nat) (h1 : a ~~~ b) (_h2 : a ~~~ b) (_h3 : a ~~~ b) :
    b ~~~ a := by grind

/-! ## Long chain: 8 hops (near BFS depth limit of 10) -/

example (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : Nat)
    (h1 : x₀ ~~~ x₁) (h2 : x₁ ~~~ x₂) (h3 : x₂ ~~~ x₃) (h4 : x₃ ~~~ x₄)
    (h5 : x₄ ~~~ x₅) (h6 : x₅ ~~~ x₆) (h7 : x₆ ~~~ x₇) (h8 : x₇ ~~~ x₈) :
    x₀ ~~~ x₈ := by grind

-- And reversed.
example (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : Nat)
    (h1 : x₀ ~~~ x₁) (h2 : x₁ ~~~ x₂) (h3 : x₂ ~~~ x₃) (h4 : x₃ ~~~ x₄)
    (h5 : x₄ ~~~ x₅) (h6 : x₅ ~~~ x₆) (h7 : x₆ ~~~ x₇) (h8 : x₇ ~~~ x₈) :
    x₈ ~~~ x₀ := by grind

/-! ## Chain at exactly BFS depth 10 -/

example (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : Nat)
    (h1 : x₀ ~~~ x₁) (h2 : x₁ ~~~ x₂) (h3 : x₂ ~~~ x₃) (h4 : x₃ ~~~ x₄)
    (h5 : x₄ ~~~ x₅) (h6 : x₅ ~~~ x₆) (h7 : x₆ ~~~ x₇) (h8 : x₇ ~~~ x₈)
    (h9 : x₈ ~~~ x₉) (h10 : x₉ ~~~ x₁₀) :
    x₀ ~~~ x₁₀ := by grind

/-! ## Chain that EXCEEDS BFS depth limit (11 hops) — expected to fail -/

-- This should fail because BFS depth limit is 10.
-- Uncomment to verify:
-- example (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ : Nat)
--     (h1 : x₀ ~~~ x₁) (h2 : x₁ ~~~ x₂) (h3 : x₂ ~~~ x₃) (h4 : x₃ ~~~ x₄)
--     (h5 : x₄ ~~~ x₅) (h6 : x₅ ~~~ x₆) (h7 : x₆ ~~~ x₇) (h8 : x₇ ~~~ x₈)
--     (h9 : x₈ ~~~ x₉) (h10 : x₉ ~~~ x₁₀) (h11 : x₁₀ ~~~ x₁₁) :
--     x₀ ~~~ x₁₁ := by grind

/-! ## Self-loops: a ~~~ a in hypotheses (should not confuse BFS) -/

example (a b : Nat) (_hloop : a ~~~ a) (h : a ~~~ b) : b ~~~ a := by grind

/-! ## Congruence with the identity function -/

section Identity
variable (id' : Nat → Nat) [MyNonExpansive id']

-- Trivial but tests that congruence works with any function.
example (a b : Nat) (h : a ~~~ b) (hid : ∀ x, id' x = x) :
    id' a ~~~ b := by grind

end Identity

/-! ## Multiple types in the same goal -/

-- Can the extension handle two different MyEquiv instances simultaneously?
-- Here we have Nat and Option Nat in the same proof context.
-- (MyEquiv (Option Nat) is provided by GrindTest.Use.)

example (a b : Nat) (h : a ~~~ b) : a ~~~ b := by grind
example (x y : Option Nat) (h : x ~~~ y) : y ~~~ x := by grind

-- Both types in the same goal.
example (a b : Nat) (x y : Option Nat)
    (h1 : a ~~~ b) (h2 : x ~~~ y) : (a ~~~ b) ∧ (y ~~~ x) := by grind

/-! ## Congruence where the function itself comes from a hypothesis -/

-- f is not a fixed symbol — it's universally quantified.
example (f : Nat → Nat) [MyNonExpansive f] (a b : Nat) (h : a ~~~ b) :
    f a ~~~ f b := by grind

/-! ## Two NonExpansive functions composed -/

section TwoFuns
variable (f g : Nat → Nat) [MyNonExpansive f] [MyNonExpansive g]

example (a b : Nat) (h : a ~~~ b) : f (g a) ~~~ f (g b) := by grind
example (a b : Nat) (h : a ~~~ b) : g (f a) ~~~ g (f b) := by grind

-- Triple composition.
example (a b : Nat) (h : a ~~~ b) : f (g (f a)) ~~~ f (g (f b)) := by grind

end TwoFuns

/-! ## NonExpansive₂ with one argument fixed, other varying through chain -/

section BinaryEdge
variable (g : Nat → Nat → Nat) [MyNonExpansive₂ g]

-- Fix first arg, vary second through a 3-step chain.
example (x a b c d : Nat)
    (h1 : a ~~~ b) (h2 : b ~~~ c) (h3 : c ~~~ d) :
    g x a ~~~ g x d := by grind

-- Fix second arg, vary first through a 3-step chain.
example (x a b c d : Nat)
    (h1 : a ~~~ b) (h2 : b ~~~ c) (h3 : c ~~~ d) :
    g a x ~~~ g d x := by grind

-- Both args vary through independent chains.
example (a b c d e f : Nat)
    (h1 : a ~~~ b) (h2 : b ~~~ c)
    (h3 : d ~~~ e) (h4 : e ~~~ f) :
    g a d ~~~ g c f := by grind

end BinaryEdge

/-! ## Congruence + transitivity interleaved -/

section Interleaved
variable (f : Nat → Nat) [MyNonExpansive f]

-- a ~~~ b (given), f b ~~~ f c (need b ~~~ c from chain through d).
example (a b c d : Nat)
    (h1 : a ~~~ b) (h2 : b ~~~ d) (h3 : d ~~~ c) :
    f a ~~~ f c := by grind

end Interleaved

/-! ## Equiv with complex arithmetic expressions on both sides -/

-- Grind must normalize both sides arithmetically, then the extension connects.
example (a b : Nat) (h : a ~~~ b) :
    (a + 0) ~~~ (0 + b) := by grind

example (a b c : Nat) (h1 : a ~~~ b) (h2 : b ~~~ c) :
    (a + 0) ~~~ (c + 0) := by grind

/-! ## Nested NonExpansive₂ -/

section NestedBinary
variable (g : Nat → Nat → Nat) [MyNonExpansive₂ g]

-- g applied to results of g: g (g a c) (g b d) ~~~ g (g b c) (g a d)
-- This requires: first arg g a c ~~~ g b c (vary first), second arg g b d ~~~ g a d (vary first).
-- But wait — the targets need a ~~~ b for both, which we have.
-- However the GOAL asks g (g a c) (g b d) ~~~ g (g b c) (g a d).
-- First arg: g a c vs g b c — needs a ~~~ b ✓
-- Second arg: g b d vs g a d — needs b ~~~ a ✓ (by symmetry)
-- Actually this may be too hard since tryCongruenceRec won't handle symmetry
-- in the sub-proof for the second arg position...
-- Let's test a simpler version first:

-- Nested: g (g a b) x ~~~ g (g c d) x where a ~~~ c and b ~~~ d.
example (a b c d x : Nat)
    (h1 : a ~~~ c) (h2 : b ~~~ d) :
    g (g a b) x ~~~ g (g c d) x := by grind

end NestedBinary

/-! ## Trigger from grind's own case analysis on Nat -/

-- Grind case-splits on n = 0 vs n > 0 (or n+1 form).
-- In each branch, different arithmetic facts become available.
example (a b n : Nat) (h1 : n = 0 → a ~~~ b) (h2 : 0 < n → a ~~~ b) :
    a ~~~ b := by grind

/-! ## Equiv goal nested inside propositional structure -/

-- The goal itself is a conjunction of equivs.
example (a b c : Nat) (h1 : a ~~~ b) (h2 : b ~~~ c) :
    (a ~~~ b) ∧ (b ~~~ c) ∧ (a ~~~ c) := by grind

-- The goal is a disjunction — grind should pick the provable disjunct.
example (a b : Nat) (h : a ~~~ b) :
    (a ~~~ b) ∨ (a ~~~ 42) := by grind

/-! ## Interaction with let bindings -/

example (a b : Nat) (h : a ~~~ b) :
    let c := a; c ~~~ b := by grind

example (a b : Nat) (h : a ~~~ b) :
    let c := a; let d := b; c ~~~ d := by grind

/-! ## Equiv between literal Nat values -/

-- Grind should derive 2 + 3 = 5 and lift to ~~~.
example : (2 + 3 : Nat) ~~~ 5 := by grind

-- Similarly with multiplication.
example : (2 * 3 : Nat) ~~~ 6 := by grind

/-! ## Large number of hypotheses (performance) -/

-- 10 variables, 9 chain links. Not deep but wide in tracked relations.
example (a b c d e f g h i j : Nat)
    (h1 : a ~~~ b) (h2 : b ~~~ c) (h3 : c ~~~ d)
    (h4 : d ~~~ e) (h5 : e ~~~ f) (h6 : f ~~~ g)
    (h7 : g ~~~ h) (h8 : h ~~~ i) (h9 : i ~~~ j) :
    a ~~~ j := by grind
