module
public import LogRank.TangentStates.Parameters

/-! The number of entropy scales, including integer rounding. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {D L s t E : ℝ} {m : ℕ}

namespace Bounds

variable (h : Bounds D L s t E m)
include h

omit h in
lemma npos : 0 < copies s := Nat.ceil_pos.mpr (exp_pos _)

lemma copies_le : (copies s:ℝ) ≤ exp (502*s) := by
  have h₁ : 1 ≤ exp (500*s) := one_le_exp_iff.mpr (by linarith [h.pos])
  refine (Nat.ceil_lt_add_one (exp_pos (500*s)).le).le.trans ?_
  rw [show 502*s = 500*s + 2*s by ring,exp_add]
  have h₂ : 2 ≤ exp (2*s) := by linarith [h.scale,add_one_le_exp (2*s)]
  linarith [mul_le_mul_of_nonneg_left h₂ (exp_pos (500*s)).le]

lemma copies_big : 64 ≤ (copies s:ℝ) * exp (-200*s)^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil (exp (500*s))) (sq_nonneg _))
  rw [sq,← exp_add,← exp_add,show 500*s + (-200*s + -200*s) = 50*s+50*s by ring,exp_add]
  have hg : 8 ≤ exp (50*s) := by linarith [add_one_le_exp (50*s), h.scale]
  nlinarith only [hg]

lemma grid_le : ((scales L s : ℕ) : ℝ) * (503*s) ≤ L/64 := by
  have := h.pos
  have hL := h.lpos
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ L / (10^5*s))
  have ht := mul_le_mul_of_nonneg_right hc.le (by positivity : 0 ≤ 10^5*s)
  rw [add_mul,div_mul_cancel₀ _ (by positivity)] at ht
  unfold scales
  linarith only [ht,h.lower,h.ambient,h.pos]

lemma grid : (((2*(m*copies s))^(scales L s) : ℕ) : ℝ) ≤ exp (L/64) := by
  have hm := h.aux
  have hn := npos (s := s)
  rw [← log_le_iff_le_exp (by positivity),Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_ofNat,← mul_assoc,log_mul (by positivity) (by positivity)]
  have ht := log_le_log (by positivity) h.copies_le
  rw [log_exp] at ht
  exact (mul_le_mul_of_nonneg_left (by linarith [h.degree] :
    log (2*(m:ℝ)) + log (copies s:ℝ) ≤ 503*s) (Nat.cast_nonneg _)).trans h.grid_le

lemma excess : 5 * (D * L) <
    (scales L s:ℝ) * ((3/4)*(-log (exp (-E))) - 2 * log 2) := by
  have hs := h.pos
  have hL := h.lpos
  have hD : 0 < D := by linarith [h.dimension]
  have hx := (div_le_iff₀ (by positivity : 0 < 10^5*s)).mp (Nat.le_ceil (L/(10^5*s)))
  unfold scales
  rw [log_exp]
  have ht : 10 * D * (10^5*s) ≤ (3/4)* - -E - 2 * log 2 := by
    nlinarith only [h.price,h.lower,h.scale,two_log.2]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) ⌈L/(10^5*s)⌉₊),
    mul_le_mul_of_nonneg_left hx hD.le,mul_pos hD hL]

end Bounds
end LogRank.TangentStates
