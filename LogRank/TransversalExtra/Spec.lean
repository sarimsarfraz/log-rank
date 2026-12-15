module

public import LogRank.Transversal.Spec

/-!
# Odd ratios and equal magnitudes through degree sixteen
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

/-- Real top coefficients cannot all have ratios of two odd integers.
The signs and magnitudes are otherwise unrestricted. -/
def MixedSixteen : Prop :=
  ∀ {I X : Type} [Fintype I] [Nonempty I] (a : I → Fin 3 → X),
    Fintype.card I ≤ 16 → Function.Injective (Function.uncurry a) →
    ∀ (c : Finset X → ℝ) (lo hi : ℝ),
    (∀ Z ⊆ ground a, value c Z = lo ∨ value c Z = hi) →
    (∀ U ⊆ ground a, c U ≠ 0 → U.card ≤ Fintype.card I) →
    (∀ U ⊆ ground a, c U ≠ 0 → U.card = Fintype.card I → ∃ x, U = word a x) →
    (∀ x, c (word a x) ≠ 0) →
    ∃ x y : I → Fin 3, ∀ p q : ℤ, Odd p → Odd q →
      (p:ℝ) * c (word a x) ≠ (q:ℝ) * c (word a y)

/-- In particular a common positive magnitude is impossible. -/
def EqualSixteen : Prop :=
  ∀ {I X : Type} [Fintype I] [Nonempty I] (a : I → Fin 3 → X),
    Fintype.card I ≤ 16 → Function.Injective (Function.uncurry a) →
    ∀ (c : Finset X → ℝ) (lo hi : ℝ),
    (∀ Z ⊆ ground a, value c Z = lo ∨ value c Z = hi) →
    (∀ U ⊆ ground a, c U ≠ 0 → U.card ≤ Fintype.card I) →
    (∀ U ⊆ ground a, c U ≠ 0 → U.card = Fintype.card I → ∃ x, U = word a x) →
    ¬ ∃ t : ℝ, 0 < t ∧ ∀ x, |c (word a x)| = t

end LogRank.Transversal
