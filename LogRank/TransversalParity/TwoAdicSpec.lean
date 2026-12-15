module

public import LogRank.TransversalParity.Spec

/-!
# Obstructions for the next two residue classes
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

/-- In the bit coefficients all the transversals have residue p
modulo 2p, and all other terms of that degree have residue zero. -/
def Pattern [Fintype I] (a : I → Fin 3 → X) (b : Finset X → ℤ) (p : ℤ) : Prop :=
  ∀ U ⊆ ground a, U.card = Fintype.card I →
    (2*p) ∣ b U - (if ∃ x, U = word a x then p else 0)

def ModularObstruction (p : ℤ) (n : ℕ) : Prop :=
  ∀ {I X : Type} [Fintype I] [Nonempty I] (a : I → Fin 3 → X),
    Fintype.card I ≤ n → Function.Injective (Function.uncurry a) →
    ∀ (b : Finset X → ℤ), BitPolynomial (ground a) b (Fintype.card I) →
    ¬ Pattern a b p

/-- Positive common magnitude on all transversals, arbitrary signs
and no extra degree-d terms on their union. -/
def EqualFifteen : Prop :=
  ∀ {I X : Type} [Fintype I] [Nonempty I] (a : I → Fin 3 → X),
    Fintype.card I ≤ 15 → Function.Injective (Function.uncurry a) →
    ∀ (c : Finset X → ℝ) (lo hi : ℝ),
    (∀ Z ⊆ ground a, value c Z = lo ∨ value c Z = hi) →
    (∀ U ⊆ ground a, c U ≠ 0 → U.card ≤ Fintype.card I) →
    (∀ U ⊆ ground a, c U ≠ 0 → U.card = Fintype.card I → ∃ x, U = word a x) →
    ¬ ∃ t : ℝ, 0 < t ∧ ∀ x, |c (word a x)| = t

end LogRank.Transversal
