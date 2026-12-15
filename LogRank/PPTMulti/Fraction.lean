module
public import LogRank.PPTMulti.Size

/-! Growth, collisions and the summable error budget. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Multi
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real Sites Sample Mirror

variable {X A : Type} {B S R U V : X → Type}
variable [Fintype X] [Fintype A] [∀ j, Fintype (B j)] [∀ j, Fintype (R j)]
  [∀ j, Fintype (S j)] [∀ j, Fintype (U j)] [∀ j, Fintype (V j)]

lemma short_cost {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/8) :
    4 * √x + 4*x ≤ 23/4 * √x := by
  have hr : 4*x ≤ 7/4 * √x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (7/4:ℝ),sq_sqrt hx]
    nlinarith only [mul_le_mul_of_nonneg_left hs hx,hx]
  linarith only [hr]

lemma trivial_cost {x : ℝ} (hx : 1/8 ≤ x) :
    2 ≤ 23/4 * √x := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by linarith only [hx])]
  linarith only [hx]

lemma charge {x y : ℝ} (hy : 0 ≤ y) (h : 3*y ≤ 2*x) :
    23/4 * √x + 32 * √y ≤ 32 * √x := by
  have hx : 0 ≤ x := by linarith only [h,hy]
  have hr : 32 * √y ≤ 105/4 * √x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt hx,sq_sqrt hy]
    linarith only [h,hy]
  linarith only [hr]

variable [∀ j, Nonempty (S j)] [∀ j, Nonempty (U j)]

lemma fraction_step (R : X → Type) [∀ j, Fintype (R j)]
    (h : ∀ j, 3*Fintype.card (S j) ≤ 2*Fintype.card (U j)) :
    3 * fraction R U ≤ 2 * fraction R S := by
  rw [fraction,fraction,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hh : 3 * (Fintype.card (S j):ℝ) ≤ 2 * Fintype.card (U j) := by exact_mod_cast h j
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (Fintype.card (R j)))]

variable [Nonempty A] [∀ j, Nonempty (B j)]

lemma collision (R : X → Type) [∀ j, Fintype (R j)]
    (h : ∀ j, 3*Fintype.card (S j) ≤ 4*Fintype.card (U j)) :
    ∑ j, (Fintype.card (R j):ℝ)^2 / Fintype.card (U j) ≤
      4 * (budget A B R * fraction R S) := by
  rw [← mul_assoc,fraction,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hj : (Fintype.card (S j):ℝ) ≤ 2 * Fintype.card (U j) := by
    exact_mod_cast (show Fintype.card (S j) ≤ 2*Fintype.card (U j) by
      have := h j
      omega)
  have he := mul_le_mul (per_group (A := A) (B := B) (R := R) j) hj
    (by positivity) (mul_nonneg (by norm_num) (budget_nn _ _ _))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (Fintype.card (R j)))]

end LogRank.PPT.Multi
