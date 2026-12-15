module
public import LogRank.SimpleDegree.Exceptional.OctonionLaws
public import Mathlib.Tactic.LinearCombination

/-! The mixed coefficients in the Albert determinant. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [CommRing F]


lemma oct_pair_symm (X U : Oct F) : octPair X U = octPair U X := by
  unfold octPair
  rw [add_comm]
  ring

/-- The two mixed coefficients in the cubic norm. This calculation
works in characteristic two and three without dividing by an integer. -/
theorem cubic_expand (x y : Albert F) (t : F) :
    cubic (x + t • y) =
    cubic x + t * cubicDerivative x y + t^2 * cubicDerivative y x + t^3 * cubic y := by
  rcases x with ⟨⟨a,b,c⟩,X,Y,Z⟩
  rcases y with ⟨⟨d,e,f⟩,U,V,W⟩
  change cubic ((a+t*d,b+t*e,c+t*f),X+t•U,Y+t•V,Z+t•W) = _
  simp only [cubic,cubicDerivative,albertPair,sharp,oct_norm_add_smul,
    oct_pair_sub_smul,oct_pair_conj]
  have ht := triple_expand X Y Z U V W t
  unfold triple at ht
  rw [ht,oct_pair_symm X U,oct_pair_symm Y V,oct_pair_symm Z W]
  ring

/-- Over any field with a third element, equality of cubic values
already determines both mixed coefficients. -/
theorem e6_iff {F : Type} [Field F] {t : F} (ht : t ≠ 0) (ht' : t ≠ 1) (g : Albert F ≃ₗ[F] Albert F) :
    g ∈ splitE6 F ↔ ∀ x, cubic (g x) = cubic x := by
  refine ⟨fun h => h.1, fun h => ⟨h,?_⟩⟩
  intro x y
  change cubicDerivative (g x) (g y) = cubicDerivative x y
  have hh (s : F) : s * cubicDerivative (g x) (g y) + s^2 * cubicDerivative (g y) (g x) =
      s * cubicDerivative x y + s^2 * cubicDerivative y x := by
    have he := h (x + s • y)
    rw [map_add,g.map_smul,cubic_expand,cubic_expand,h x,h y] at he
    linear_combination he
  apply mul_left_cancel₀ (mul_ne_zero ht (sub_ne_zero.mpr ht'))
  linear_combination t^2 * hh 1 - hh t

end LogRank.Exceptional
