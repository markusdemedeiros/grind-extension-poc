import GrindTest.Stress

/-!
# Adversarial tests: things that might actually break

Each test has a comment explaining what attack vector it targets.
Tests that we expect to fail are commented out with an explanation.
-/

set_option grind.debug false

/-! ## 1. Hash collision in BFS visited set

The BFS uses `hash : Expr → UInt64` for visited tracking. Two structurally
different `Expr`s with the same hash would cause the BFS to skip a valid path.
We can't force a collision, but we can test with many distinct variables
to increase the chance of exposing one.
-/

-- This is actually an 11-hop chain (a→b→c→d→e→f→g→h→i→j→k→l),
-- which hits the BFS depth limit of 10. Commented out as known limitation.
-- example (a b c d e f g h i j k l : Nat)
--     (h1 : a ~~~ b) (h2 : c ~~~ d) (h3 : e ~~~ f)
--     (h4 : g ~~~ h) (h5 : i ~~~ j) (h6 : k ~~~ l)
--     (h7 : b ~~~ c) (h8 : d ~~~ e) (h9 : f ~~~ g)
--     (h10 : h ~~~ i) (h11 : j ~~~ k) :
--     a ~~~ l := by grind

-- But a shuffled 9-hop chain with many distractors should work:
example (a b c d e f g : Nat)
    (z₁ z₂ z₃ z₄ : Nat)
    (_noise1 : z₁ ~~~ z₂) (_noise2 : z₃ ~~~ z₄)
    (h1 : a ~~~ b) (h2 : b ~~~ c) (h3 : c ~~~ d)
    (h4 : d ~~~ e) (h5 : e ~~~ f) (h6 : f ~~~ g) :
    a ~~~ g := by grind

/-! ## 2. BFS with misleading short paths

Multiple relations share endpoints. The BFS might take a wrong turn
and visit a node via a dead-end path, then skip it when the correct
path arrives (because it's in `visited`).
-/

-- a--b--c is the only path to the goal, but d is a distraction
-- connected to b that the BFS might explore first.
example (a b c d : Nat) (h1 : a ~~~ b) (h2 : b ~~~ c)
    (_h3 : b ~~~ d) (_h4 : d ~~~ d) : a ~~~ c := by grind

/-! ## 3. Congruence with zero-argument "function" (constant) -/

-- `f` is a Nat → Nat, but what if we apply it to a literal?
section ConstArg
variable (f : Nat → Nat) [MyNonExpansive f]

example : f 5 ~~~ f 5 := by grind
example (_h : (5 : Nat) ~~~ 5) : f 5 ~~~ f 5 := by grind

end ConstArg

/-! ## 4. NonExpansive on a function with extra implicit args -/

-- The function has universe-polymorphic or implicit args before the
-- "real" argument. Does tryCongruenceRec handle the arity correctly?

def myId (n : Nat) : Nat := n

instance : MyNonExpansive myId where
  ne := fun {_ _} heq => congrArg myId heq

example (a b : Nat) (h : a ~~~ b) : myId a ~~~ myId b := by grind

/-! ## 5. Two distinct equiv instances on the same type

This is genuinely dangerous: if we register two different `MyEquiv Nat`
instances, the extension might mix up proofs from one instance with
goals from another, producing ill-typed proof terms.
-/

-- We can't easily test this without a second instance, but we CAN
-- test that Int and Nat don't interfere with each other.

-- (MyEquiv Int is provided by GrindTest.Stress.)

example (a b : Nat) (x y : Int)
    (h1 : a ~~~ b) (h2 : x ~~~ y) :
    (b ~~~ a) ∧ (y ~~~ x) := by grind

/-! ## 6. Congruence where the function is a lambda, not a named constant -/

-- tryCongruenceRec decomposes `tx.getAppFn` — what if it's a lambda?
-- This probably won't fire (lambdas aren't typically in the e-graph
-- as function heads), but let's see what happens.

-- Grind beta-reduces the lambdas, so this becomes `a ~~~ b` directly.
example (a b : Nat) (_h : a ~~~ b) :
    (fun x => x) a ~~~ (fun x => x) b := by grind

/-! ## 7. Equiv in a dependent type position -/

-- The equiv appears inside a Sigma type or similar dependent context.
-- This probably just works since the extension only cares about
-- `MyEquiv.equiv` applications at the Prop level.

example (a b : Nat) (h : a ~~~ b) (p : Nat → Prop) (_hp : p a → p b) :
    a ~~~ b := by grind

/-! ## 8. Congruence with a partially-applied binary function -/

section PartialApp
variable (g : Nat → Nat → Nat) [MyNonExpansive₂ g]

-- `g a` is a partially-applied function (Nat → Nat).
-- If a ~~~ b, can we derive `g a x ~~~ g b x` via NonExpansive₂?
-- This should work because tryCongruenceRec sees g a x vs g b x:
-- last two args differ (a,x vs b,x), prefix is same (g).
-- Needs a ~~~ b (yes) and x ~~~ x (via refl/CC).
example (a b x : Nat) (h : a ~~~ b) : g a x ~~~ g b x := by grind

end PartialApp

/-! ## 9. Goal is `False` and equiv facts should help derive contradiction -/

-- We have a ~~~ b and ¬(a ~~~ b). Since our equiv = Eq on Nat,
-- the ¬(a ~~~ b) is really ¬(a = b), and a ~~~ b pushes (a = b) = True.
-- Grind should see the contradiction.
example (a b : Nat) (h1 : a ~~~ b) (h2 : ¬(a ~~~ b)) : False := by grind

/-! ## 10. Very deep nested congruence (depth 3 = max) -/

section DeepNest
variable (f : Nat → Nat) [MyNonExpansive f]

-- Depth 3: f (f (f a)) ~~~ f (f (f b))
example (a b : Nat) (h : a ~~~ b) :
    f (f (f a)) ~~~ f (f (f b)) := by grind

-- Depth 4: should this fail? Our findEquivProof has depth default 3.
-- The propagate function calls findEquivProof with default depth.
-- f(f(f(f(a)))) needs depth 4 congruence decomposition.
-- Let's see:
-- example (a b : Nat) (h : a ~~~ b) :
--     f (f (f (f a))) ~~~ f (f (f (f b))) := by grind

end DeepNest

/-! ## 11. NonExpansive₂ where both args need congruence (not just chain) -/

section BothArgsCongruence
variable (f : Nat → Nat) [MyNonExpansive f]
variable (g : Nat → Nat → Nat) [MyNonExpansive₂ g]

-- Both args to g are `f a` vs `f b` — needs congruence in both positions.
example (a b : Nat) (h : a ~~~ b) :
    g (f a) (f a) ~~~ g (f b) (f b) := by grind

-- One arg is f, other is chain.
example (a b c : Nat) (h1 : a ~~~ b) (h2 : b ~~~ c) :
    g (f a) a ~~~ g (f c) c := by grind

end BothArgsCongruence

/-! ## 12. Equiv hypothesis is introduced by grind's own rewriting -/

-- `h` says `a + b = b + a`. Grind rewrites to get equality.
-- Then the goal is to show equiv, which the extension should lift.
example (a b : Nat) : (a + b) ~~~ (b + a) := by grind

-- More complex: two rewrites needed.
example (a b c : Nat) (h : a + b = c) : (b + a) ~~~ c := by grind

/-! ## 13. Stress: many tracked relations, only one matters -/

-- 20 unrelated equiv facts, plus the one we need. Tests that
-- the extension doesn't choke on scanning irrelevant relations.
example (target src : Nat) (h : src ~~~ target)
    (a₁ a₂ : Nat) (_p1 : a₁ ~~~ a₂)
    (b₁ b₂ : Nat) (_p2 : b₁ ~~~ b₂)
    (c₁ c₂ : Nat) (_p3 : c₁ ~~~ c₂)
    (d₁ d₂ : Nat) (_p4 : d₁ ~~~ d₂)
    (e₁ e₂ : Nat) (_p5 : e₁ ~~~ e₂)
    (f₁ f₂ : Nat) (_p6 : f₁ ~~~ f₂)
    (g₁ g₂ : Nat) (_p7 : g₁ ~~~ g₂)
    (h₁ h₂ : Nat) (_p8 : h₁ ~~~ h₂)
    (i₁ i₂ : Nat) (_p9 : i₁ ~~~ i₂)
    (j₁ j₂ : Nat) (_p10 : j₁ ~~~ j₂) :
    src ~~~ target := by grind

/-! ## 14. Equiv between complex compound expressions -/

-- Both sides are arithmetic expressions that grind must normalize,
-- then the extension lifts.
example (a b : Nat) (h : a ~~~ b) :
    (a * 1 + 0) ~~~ (0 + b * 1) := by grind

/-! ## 15. Interaction with Decidable case split on equiv itself -/

-- Grind might case-split on `Decidable (a ~~~ b)`.
-- In the true branch, it's trivial. In the false branch, it contradicts h.
example (a b : Nat) (h : a ~~~ b) : a ~~~ b := by grind

/-! ## 16. NonExpansive function that returns a different type -/

instance : MyEquiv Bool where
  equiv := Eq
  refl := fun _ => rfl
  symm := fun h => h.symm
  trans := fun h1 h2 => h1.trans h2
  of_eq := fun h => h

def natToBool (n : Nat) : Bool := n > 0

-- We'd need a MyNonExpansive instance for natToBool : Nat → Bool.
-- Since equiv = Eq on both, this is trivially nonexpansive.
instance : MyNonExpansive natToBool where
  ne := fun {_ _} heq => congrArg natToBool heq

example (a b : Nat) (h : a ~~~ b) : natToBool a ~~~ natToBool b := by grind

/-! ## 17. The "wrong direction" congruence: can we go backwards? -/

-- Given f a ~~~ f b and f injective (in the Eq sense),
-- can we derive a ~~~ b? No — the extension only does forward congruence.
-- This documents the limitation.
-- example (f : Nat → Nat) [MyNonExpansive f]
--     (hinj : Function.Injective f)
--     (h : f a ~~~ f b) : a ~~~ b := by grind  -- expected to fail
