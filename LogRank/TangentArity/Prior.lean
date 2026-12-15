module
public import LogRank.PowersBlocks.Pinching

/-!
# A discrete reference centered on a real number

Truncating the two geometric tails independently permits an arbitrary
offset of the eigenvalue spectrum. No estimate on the number of bins
enters the entropy loss.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy PowersBlocks Matrix Finset Real
open scoped Classical Matrix

def tailPrimitive (L x : ℝ) := min 1 (exp (x/L))

lemma primitive_nn (L x : ℝ) : 0 ≤ tailPrimitive L x :=
  le_min zero_le_one (exp_pos _).le

lemma primitive_le (L x : ℝ) : tailPrimitive L x ≤ 1 := min_le_left _ _

lemma tailPrimitive_mono {L x y : ℝ} (hL : 0 < L) (h : x ≤ y) :
    tailPrimitive L x ≤ tailPrimitive L y :=
  min_le_min_left 1 (exp_le_exp.mpr (div_le_div_of_nonneg_right h hL.le))

lemma primitive_step {L x : ℝ} (hL : 0 < L) (hx : x ≤ 0) :
    exp (x/L) ≤ (L+1) * (tailPrimitive L x - tailPrimitive L (x-1)) := by
  have h₁ := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hx hL.le)
  have h₂ := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith : x-1 ≤ 0) hL.le)
  rw [tailPrimitive,tailPrimitive,min_eq_right h₁,min_eq_right h₂]
  have h₃ : L+1 ≤ L*exp (1/L) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (1/L)) hL.le
    rw [mul_add,mul_one_div,mul_one,div_self hL.ne'] at h
    linarith only [h]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (exp_pos ((x-1)/L)).le
  rw [mul_assoc L,← exp_add,show 1/L+(x-1)/L=x/L by ring] at h₄
  linarith only [h₄]

def envelope (L x : ℝ) (n : ℕ) : ℝ :=
  (L+1) * (tailPrimitive L (x-n) - tailPrimitive L ((n:ℝ)-1-x))

lemma prior_step {L : ℝ} (hL : 0 < L) (x : ℝ) (n : ℕ) :
    exp (-|(n:ℝ)-x|/L) ≤ envelope L x n - envelope L x (n+1) := by
  unfold envelope
  rw [Nat.cast_succ, add_sub_cancel_right, ← sub_sub]
  rcases le_total (n:ℝ) x with h|h
  · rw [abs_of_nonpos (by linarith : (n:ℝ)-x ≤ 0),neg_neg]
    have h₁ := tailPrimitive_mono hL (by linarith : x-n-1 ≤ x-n)
    have h₂ := primitive_step hL (by linarith : (n:ℝ)-x ≤ 0)
    rw [show (n:ℝ) - 1 - x = (n:ℝ)-x-1 by ring]
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ L+1)]
  · rw [abs_of_nonneg (by linarith : 0 ≤ (n:ℝ)-x),neg_sub]
    have h₁ := tailPrimitive_mono hL (by linarith : (n:ℝ)-1-x ≤ n-x)
    have h₂ := primitive_step hL (by linarith : x-n ≤ 0)
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ L+1)]

lemma prior_sum {L : ℝ} (hL : 0 < L) (x : ℝ) (n : ℕ) :
    (∑ j : Fin n, exp (-|(j.val:ℝ)-x|/L)) ≤ 2*(L+1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => exp (-|(j:ℝ)-x|/L))]
  refine (sum_le_sum fun i _ => prior_step hL x i).trans ?_
  rw [sum_range_sub']
  unfold envelope
  have h₁ : tailPrimitive L (x-↑(0:ℕ)) - tailPrimitive L (↑(0:ℕ)-1-x) ≤ 1 :=
    (sub_le_self _ (primitive_nn _ _)).trans (primitive_le _ _)
  have h₂ : -1 ≤ tailPrimitive L (x-↑n) - tailPrimitive L (↑n-1-x) := by
    linarith only [primitive_nn L (x-↑n),primitive_le L (↑n-1-x)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ L+1),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ L+1)]

end LogRank.TangentArity

