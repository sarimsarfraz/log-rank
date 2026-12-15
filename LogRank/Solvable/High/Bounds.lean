module
public import LogRank.Solvable.High.Scale

/-! # Explicit stretched-exponential and subpower estimates -/
@[expose] public section
noncomputable section
namespace LogRank.Solvable.High
open Real

variable {r : ℕ}

lemma cost_le (hr : 0 < r) :
    1390 * (level r ^ 500)^3 * scale r ^ 6 ≤ exp (10^15 * log (2*(r:ℝ)) ^ (3/4:ℝ)) := by
  have hk := level_one hr
  have hk' := zero_lt_one.trans_le hk
  have hl := scale_pos r
  calc
    _ ≤ level r * (level r ^ 500)^3 * level r ^ 6 := by
      have hc := level_large hr
      have hs := scale_le_level hr
      gcongr
    _ = level r ^ (500*3+1+6) := by rw [← pow_mul, ← pow_succ', ← pow_add]
    _ ≤ level r ^ 5000 := pow_le_pow_right₀ hk (by decide)
    _ = _ := by
      rw [level,← exp_nat_mul,← root_three hr]
      congr 1
      push_cast
      ring

lemma coset_cost_le (hr : 0 < r) :
    346 * (level r ^ 500)^3 * scale r ^ 5 ≤ exp (10^15 * log (2*(r:ℝ)) ^ (3/4:ℝ)) := by
  refine le_trans ?_ (cost_le hr)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num)
      (pow_nonneg (pow_nonneg (zero_le_one.trans (level_one hr)) 500) 3))
    (pow_le_pow_right₀ (one_le_scale _) (by decide)) (pow_nonneg (scale_pos _).le 5)
    (by have := level_one hr; positivity)

def factor (ε : ℝ) := exp (10^15 * (10^15 / ε)^3) * 2^ε

lemma factor_pos (ε : ℝ) : 0 < factor ε := by unfold factor; positivity

lemma cost_le_subpower (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    exp (10^15 * log (2*(r:ℝ)) ^ (3/4:ℝ)) ≤ factor ε * (r:ℝ)^ε := by
  have ht := root_nonneg hr
  rw [factor,mul_assoc,← mul_rpow (by norm_num) (Nat.cast_nonneg _),
    rpow_def_of_pos (by positivity : 0 < 2*(r:ℝ)), ← exp_add, exp_le_exp,
    ← root_three hr, ← root_four hr]
  rcases le_total (root r) (10^15 / ε) with h | h
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h _) (by norm_num)) (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp h) (pow_nonneg ht 3)]

end LogRank.Solvable.High
