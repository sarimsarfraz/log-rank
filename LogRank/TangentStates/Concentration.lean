module
public import LogRank.TangentStates.Parameters

/-! The likelihood budget after restricting first to a good event and then balancing. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {D L s t E : ℝ} {m : ℕ}

namespace Bounds

variable (h : Bounds D L s t E m)
include h

lemma absorb : L ≤ exp (L/64) := by
  rw [show L/64 = L/128 + L/128 by ring,exp_add]
  have h₁ : 0 ≤ L/128 + 1 := by linarith [h.large]
  have h₂ := mul_self_le_mul_self h₁ (add_one_le_exp (L/128))
  nlinarith only [h₂,mul_nonneg (show 0 ≤ L by linarith [h.large])
    (show 0 ≤ L-10^6 by linarith [h.large]),h.large]

lemma signal : 3 * exp (-200*s) ≤ exp (-100*s) := by
  rw [show -100*s = 100*s + -200*s by ring, exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (100*s),h.scale]) (exp_pos _).le

lemma cost : 1 / exp t ≤ exp (-200*s) * exp (-t/2) := by
  rw [one_div,← exp_neg,← exp_add,exp_le_exp]
  linarith only [h.lower,h.threshold,h.pos]

lemma shift : 2 / exp (500*s) + exp (-500*s) + exp (-500*s) ≤ exp (-200*s)^2/8 := by
  have ht : 32 ≤ exp (100*s) := by linarith [h.scale,add_one_le_exp (100*s)]
  rw [div_eq_mul_inv,← exp_neg,← neg_mul,sq,← exp_add,
    show -200*s + -200*s = 100*s + -500*s by ring, exp_add]
  linarith only [mul_le_mul_of_nonneg_right ht (exp_pos (-500*s)).le]

lemma error : 2 * exp (-1 * exp L * exp (-500*s)^2) ≤
    exp (-500*s) * (exp (-200*s) * exp (-(exp (L/4) * (D*L)))) := by
  have hl := h.lpos
  have hd : 0 ≤ D := by linarith [h.dimension]
  have hp : exp (L/4) * (D*L) ≤ exp (L/2) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (h.dim_le.trans h.absorb) h.absorb hl.le
      (exp_pos _).le) (exp_pos (L/4)).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith
  have hn : log 2 + 700*s ≤ exp (L/2) := by
    linarith only [two_log.2,h.scale,h.lower,h.ambient,add_one_le_exp (L/2)]
  have he : 2 * exp (L/2) ≤ exp (L+(-500*s + -500*s)) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (exp_pos _).ne',
      log_exp,log_exp]
    linarith only [two_log.2,h.scale,h.lower,h.ambient]
  rw [neg_one_mul,neg_mul,sq,← exp_add,← exp_add,← log_le_log_iff (by positivity)
    (by positivity),log_mul (by norm_num) (exp_pos _).ne',log_exp,
    ← exp_add,← exp_add,log_exp]
  linarith only [he,hp,hn]

end Bounds
end LogRank.TangentStates
