module
public import LogRank.TangentStates.Grid
public import LogRank.TangentStates.Concentration

/-! Rare reference probabilities throughout all the entropy scales. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {D L s t E : ℝ} {m : ℕ}

namespace Bounds

variable (h : Bounds D L s t E m)
include h

lemma first_price : exp (500*s) * ((copies s:ℝ) * exp (-t/2)) ≤ exp (-2*E) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.copies_le
    (exp_pos (-t/2)).le) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [h.lower,h.threshold,h.pos]

lemma entropy_price : (1 + log 2 -
    (((2*(m*copies s))^(scales L s) : ℕ):ℝ) * log (exp (-E))) / exp (L/4) ≤ exp (-2*E) := by
  have h₁ : 1 + log 2 ≤ exp (L/32) := by
    linarith only [h.large,two_log.2,add_one_le_exp (L/32)]
  have h₂ : (((2*(m*copies s))^(scales L s) : ℕ):ℝ) * E ≤ exp (L/32) := by
    refine (mul_le_mul h.grid ((show E ≤ L by linarith [h.epos,h.ambient]).trans h.absorb)
      h.epos.le (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  rw [log_exp,div_le_iff₀ (exp_pos _)]
  refine le_trans (b := 2*exp (L/32)) (by linarith only [h₁,h₂]) ?_
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (exp_pos _).ne',
    log_mul (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp,log_exp]
  linarith only [h.large,h.ambient,two_log.2]

lemma reference : 2 * (exp (500*s) * ((copies s:ℝ) * exp (-t/2))) + 2 *
    ((1 + log 2 - (((2*(m*copies s))^(scales L s) : ℕ):ℝ) * log (exp (-E))) /
      exp (L/4)) < exp (-E) * (exp (-200*s)^2/4) := by
  have h₀ : 16 < exp (E - 400*s) := by
    linarith only [h.scale,h.lower,add_one_le_exp (E-400*s)]
  have hu := mul_lt_mul_of_pos_right h₀ (exp_pos (-2*E))
  rw [← exp_add,show E-400*s + -2*E = -E + (-200*s + -200*s) by ring,
    exp_add,exp_add] at hu
  linarith only [h.first_price,h.entropy_price,hu]

end Bounds
end LogRank.TangentStates
