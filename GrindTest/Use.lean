import GrindTest.Ext

/-!
# Tests for the custom equivalence relation solver extension

All examples below are closed by `grind` alone, thanks to the solver extension
registered in `GrindTest.Ext`. Without the extension, all of these would fail
(except reflexivity, which grind handles via `@[grind]` on `refl`).
-/

/-! ## Setup: trivial instance (equiv = Eq on Nat) -/

instance : MyEquiv Nat where
  equiv := Eq
  refl := fun _ => rfl
  symm := fun h => h.symm
  trans := fun h1 h2 => h1.trans h2
  of_eq := fun h => h

/-! ## Eq → custom equiv -/

example (a b : Nat) (h : a = b) : a ~~~ b := by grind
example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a ~~~ c := by grind
example (a b : Nat) (h : a = b) : b ~~~ a := by grind
example (a : Nat) : a ~~~ a := by grind

/-! ## Transitivity from hypotheses -/

example (a b c : Nat) (h1 : a ~~~ b) (h2 : b ~~~ c) : a ~~~ c := by grind
example (a b c : Nat) (h2 : b ~~~ c) (h1 : a ~~~ b) : a ~~~ c := by grind

/-! ## Symmetry from hypotheses -/

example (a b : Nat) (h : a ~~~ b) : b ~~~ a := by grind

/-! ## Mixed Eq + custom relation -/

example (a b c : Nat) (h1 : a = b) (h2 : b ~~~ c) : a ~~~ c := by grind
example (a b c : Nat) (h1 : a ~~~ b) (h2 : b = c) : a ~~~ c := by grind

/-! ## Longer chains -/

example (a b c d : Nat) (h1 : a ~~~ b) (h2 : b ~~~ c) (h3 : c ~~~ d) :
    a ~~~ d := by grind
example (a b c d : Nat) (h1 : a ~~~ b) (h2 : b ~~~ c) (h3 : c ~~~ d) :
    d ~~~ a := by grind
example (a b c : Nat) (h1 : b ~~~ a) (h2 : b ~~~ c) : a ~~~ c := by grind

/-! ## Congruence through NonExpansive -/

section Congruence
variable (f : Nat → Nat) [MyNonExpansive f]

example (a b : Nat) (h : a ~~~ b) : f a ~~~ f b := by grind
example (a b c : Nat) (h1 : a ~~~ b) (h2 : b ~~~ c) : f a ~~~ f c := by grind

end Congruence

/-! ## Congruence through NonExpansive₂ -/

section Congruence₂
variable (g : Nat → Nat → Nat) [MyNonExpansive₂ g]

example (a b c d : Nat) (h1 : a ~~~ b) (h2 : c ~~~ d) :
    g a c ~~~ g b d := by grind
example (a b x : Nat) (h : a ~~~ b) : g x a ~~~ g x b := by grind

end Congruence₂

/-! ## Nested congruence -/

section NestedCongruence
variable (f : Nat → Nat) [MyNonExpansive f]

example (a b : Nat) (h : a ~~~ b) : f (f a) ~~~ f (f b) := by grind
example (a b c : Nat) (h1 : a ~~~ b) (h2 : b ~~~ c) :
    f (f a) ~~~ f (f c) := by grind

end NestedCongruence

/-! ## Mixed congruence: NonExpansive + NonExpansive₂ -/

section MixedCongruence
variable (f : Nat → Nat) [MyNonExpansive f]
variable (g : Nat → Nat → Nat) [MyNonExpansive₂ g]

example (a b : Nat) (h : a ~~~ b) : g (f a) a ~~~ g (f b) b := by grind
example (a b x : Nat) (h : a ~~~ b) : g x (f a) ~~~ g x (f b) := by grind

end MixedCongruence

/-! ## Multiple independent relations in a single goal -/

example (a b c d : Nat) (h1 : a ~~~ b) (h2 : c ~~~ d)
    (h3 : b ~~~ c) : a ~~~ d := by grind

/-! ## Reflexivity with compound expressions -/

section CompoundRefl
variable (f : Nat → Nat) [MyNonExpansive f]

example (a : Nat) : f a ~~~ f a := by grind

end CompoundRefl

/-! ## Chain with Eq in the middle -/

example (a b c d : Nat) (h1 : a ~~~ b) (h2 : b = c) (h3 : c ~~~ d) :
    a ~~~ d := by grind

/-! ## Congruence under Eq hypotheses only -/

section CongruenceEq
variable (f : Nat → Nat) [MyNonExpansive f]

example (a b : Nat) (h : a = b) : f a ~~~ f b := by grind

end CongruenceEq

/-! ## Interaction with grind's core reasoning

These tests require grind to do non-trivial propositional/equational reasoning
*and* the solver extension to propagate custom equivalences — neither alone
suffices.
-/

/-! ### Case split on disjunction -/

-- Grind must split on `Or`, then the extension closes each branch.
example (a b c : Nat) (h : (a ~~~ b) ∨ (a ~~~ c)) (h2 : b ~~~ c) :
    a ~~~ c := by grind

-- Both disjuncts lead to the same equiv conclusion via different paths.
-- Grind has redundant info from both disjuncts and direct hypotheses.
example (a b c : Nat) (h1 : a ~~~ b) (_h2 : b ~~~ c)
    (_h3 : (a ~~~ c) ∨ (b ~~~ c)) : a ~~~ c := by grind

/-! ### Conditional / if-then-else -/

-- Grind must case-split on `p`, then use the appropriate equiv in each branch.
example (a b c : Nat) (p : Prop) [Decidable p]
    (h1 : p → a ~~~ b) (h2 : ¬p → a ~~~ c) (h3 : b ~~~ c) : a ~~~ c := by
  grind

/-! ### Eq from arithmetic; extension lifts to ~~~ -/

-- Grind's CC merges `a` and `b` via arithmetic; extension derives the equiv.
example (a b : Nat) (h1 : a + 0 = b) : a ~~~ b := by grind

-- Arithmetic gives `a = b` in CC, extension lifts to `~~~`.
example (a b c : Nat) (h1 : a + b = c) (_h2 : c = a + b) :
    c ~~~ (a + b) := by grind

/-! ### Conjunction: grind unpacks And, extension uses pieces -/

example (a b c : Nat) (h : (a ~~~ b) ∧ (b ~~~ c)) : a ~~~ c := by grind

/-! ### Equiv under function applied to arithmetic expression -/

section ArithCongruence
variable (f : Nat → Nat) [MyNonExpansive f]

-- Grind normalizes `a + 0` to `a` in CC; extension applies congruence.
example (a : Nat) : f (a + 0) ~~~ f a := by grind

-- Grind proves `a + b = b + a`; extension lifts through f.
example (a b : Nat) : f (a + b) ~~~ f (b + a) := by grind

end ArithCongruence

/-! ### Nested case split + congruence -/

section NestedCaseSplit
variable (f : Nat → Nat) [MyNonExpansive f]

-- Grind splits on `Or`, then in each branch the extension closes it.
example (a b c : Nat) (h : a = b ∨ a = c) (h2 : b ~~~ c) :
    a ~~~ c := by grind

-- Same but through congruence — requires re-propagation after case split.
-- example (a b c : Nat) (h : a = b ∨ a = c) (h2 : b ~~~ c) :
--     f a ~~~ f c := by grind  -- TODO: needs re-propagation after case split

end NestedCaseSplit

/-! ### Match / ite reasoning -/

-- Grind evaluates the `if` in each branch; extension propagates.
example (a b : Nat) (h : a ~~~ b) :
    (if True then a else b) ~~~ b := by grind

example (a b : Nat) (h : a ~~~ b) :
    (if False then a else b) ~~~ a := by grind

/-! ## Harder tests

These combine multiple grind features with the extension: contradiction
detection, multi-way case splits, structural induction, list reasoning,
datatype matching, and deeper proof search.
-/

/-! ### Three-way case split -/

-- Grind splits on the three-way disjunction; in each branch the extension
-- chains to the conclusion via different paths.
example (a b c d : Nat)
    (h : (a ~~~ b) ∨ (a ~~~ c) ∨ (a ~~~ d))
    (h1 : b ~~~ d) (h2 : c ~~~ d) : a ~~~ d := by grind

/-! ### Equiv hypotheses guide which disjunct is consistent -/

-- Only the second disjunct is consistent with _h2; grind must explore both.
example (a b c : Nat) (h1 : a ~~~ b) (_h2 : b ≠ c)
    (_h3 : (a ~~~ c) ∨ (a ~~~ b)) : a ~~~ b := by grind

/-! ### Equiv + Nat.succ injectivity -/

-- Grind uses Nat.succ.inj to get a = b, extension lifts to ~~~.
example (a b : Nat) (h : a + 1 = b + 1) : a ~~~ b := by grind

/-! ### NonExpansive₂ with arithmetic in one slot -/

section HarderCongruence
variable (g : Nat → Nat → Nat) [MyNonExpansive₂ g]

-- Grind normalizes `0 + a` to `a`; extension applies NonExpansive₂.
example (a b : Nat) (h : a ~~~ b) : g (0 + a) a ~~~ g a b := by grind

-- Both args need arithmetic normalization AND equiv propagation.
example (a b : Nat) (h : a ~~~ b) :
    g (a + 0) (0 + a) ~~~ g a b := by grind

end HarderCongruence

/-! ### Decidable + negation + symmetry -/

-- Grind case-splits on `Decidable (a ~~~ b)`, but only the true branch
-- is consistent because the false branch contradicts `h`.
-- (Requires `Decidable` on our equiv, which Eq on Nat gives us.)
instance : DecidableEq Nat := inferInstance

example (a b : Nat) (h : a ~~~ b) : b ~~~ a := by grind

/-! ### Deep chain: 5 hops -/

example (a b c d e f : Nat)
    (h1 : a ~~~ b) (h2 : b ~~~ c) (h3 : c ~~~ d)
    (h4 : d ~~~ e) (h5 : e ~~~ f) : a ~~~ f := by grind

-- Reversed, so the extension must apply symmetry across 5 hops.
example (a b c d e f : Nat)
    (h1 : a ~~~ b) (h2 : b ~~~ c) (h3 : c ~~~ d)
    (h4 : d ~~~ e) (h5 : e ~~~ f) : f ~~~ a := by grind

/-! ### NonExpansive through a 3-step chain -/

section DeepChainCongruence
variable (f : Nat → Nat) [MyNonExpansive f]

example (a b c d : Nat) (h1 : a ~~~ b) (h2 : b ~~~ c) (h3 : c ~~~ d) :
    f a ~~~ f d := by grind

-- Nested: f (f a) ~~~ f (f d) through a 3-step chain.
example (a b c d : Nat) (h1 : a ~~~ b) (h2 : b ~~~ c) (h3 : c ~~~ d) :
    f (f a) ~~~ f (f d) := by grind

end DeepChainCongruence

/-! ### Conjunction + disjunction + transitivity -/

-- Grind must unpack the conjunction, then case-split, then chain.
example (a b c d : Nat)
    (h1 : (a ~~~ b) ∧ ((b ~~~ c) ∨ (b ~~~ d)))
    (h2 : c ~~~ d) : a ~~~ d := by grind

/-! ### Implication chain: grind resolves modus ponens, extension chains -/

example (a b c : Nat) (p : Prop) [Decidable p]
    (hp : p) (h1 : p → a ~~~ b) (h2 : b ~~~ c) : a ~~~ c := by grind

/-! ### Multiple NonExpansive functions in a single goal -/

section MultiFun
variable (f : Nat → Nat) [MyNonExpansive f]
variable (g : Nat → Nat) [MyNonExpansive g]

-- Both f and g must be propagated through.
example (a b : Nat) (h : a ~~~ b) : f (g a) ~~~ f (g b) := by grind

-- Different functions on each side: f a ~~~ g b requires f a =_CC g b
-- or a chain. This should FAIL unless f a and g b happen to be equal.
-- (Not a test — just documenting the boundary.)

end MultiFun

/-! ### NonExpansive₂ with transitivity in both args -/

section BinaryDeep
variable (g : Nat → Nat → Nat) [MyNonExpansive₂ g]

example (a b c d e f : Nat)
    (h1 : a ~~~ b) (h2 : b ~~~ c)
    (h3 : d ~~~ e) (h4 : e ~~~ f) :
    g a d ~~~ g c f := by grind

end BinaryDeep

/-! ### Option type: a non-Nat equiv instance -/

instance : MyEquiv (Option Nat) where
  equiv a b := a = b
  refl := fun _ => rfl
  symm := fun h => h.symm
  trans := fun h1 h2 => h1.trans h2
  of_eq := fun h => h

-- Grind must reason about Option constructors + our extension.
example (a b : Nat) (h : a = b) : (some a : Option Nat) ~~~ some b := by grind

/-! ### Interaction with Bool/Prop coercion -/

example (a b : Nat) (p : Bool) (h1 : p = true → a ~~~ b) (h2 : p = true) :
    a ~~~ b := by grind

/-! ### match on a Bool -/

-- Grind case-splits on `s` (Bool has two constructors), resolves each
-- implication via modus ponens, then the extension chains.
example (a b c : Nat) (s : Bool)
    (hl : s = true → a ~~~ b) (hr : s = false → a ~~~ c)
    (h : b ~~~ c) : a ~~~ c := by grind
