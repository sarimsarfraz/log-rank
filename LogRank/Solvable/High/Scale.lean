module
public import LogRank.Solvable.High.Descent

/-!
# A uniform choice of parameters

Write t = log(2r)^(1/4). Take d = floor(t/10^11) and
K = exp(2·10^11 t³). If d = 0 the rank itself is at most K,
so the same bound holds without invoking the inverse estimate.
-/
@[expose] public section
noncomputable section
namespace LogRank.Solvable.High
open GroupEntropy GroupEntropy.Table Real
open scoped Classical

def root (r : ℕ) : ℝ := log (2 * (r:ℝ)) ^ (1/4:ℝ)

def level (r : ℕ) : ℝ := exp (2 * 10^11 * root r ^ 3)

variable {r : ℕ}

lemma half_le_log (hr : 0 < r) : 1/2 ≤ log (2 * (r:ℝ)) := by
  have hr' : 1 ≤ (r:ℝ) := Nat.one_le_cast.mpr hr
  exact GroupEntropy.half_le_log_two.trans (log_le_log (by norm_num) (by linarith only [hr']))

lemma root_nonneg (hr : 0 < r) : 0 ≤ root r :=
  rpow_nonneg (by linarith only [half_le_log hr]) _

lemma root_four (hr : 0 < r) : root r ^ 4 = log (2 * (r:ℝ)) := by
  have ht := half_le_log hr
  unfold root
  rw [← rpow_mul_natCast (by linarith only [ht])]
  norm_num

lemma root_three (hr : 0 < r) : root r ^ 3 = log (2 * (r:ℝ)) ^ (3/4:ℝ) := by
  have ht := half_le_log hr
  unfold root
  rw [← rpow_mul_natCast (by linarith only [ht])]
  congr 1
  norm_num

lemma half_le_root (hr : 0 < r) : 1/2 ≤ root r := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (root_nonneg hr)
  rw [root_four hr]
  linarith only [half_le_log hr]

lemma level_large (hr : 0 < r) : 1390 ≤ level r := by
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [pow_le_pow_left₀ (by norm_num) (half_le_root hr) 3]

lemma level_one (hr : 0 < r) : 1 ≤ level r := by linarith only [level_large hr]

lemma scale_le_level (hr : 0 < r) : scale r ≤ level r := by
  have hr' : 1 ≤ (r:ℝ) := Nat.one_le_cast.mpr hr
  have ht := root_nonneg hr
  have h₂ := pow_le_pow_left₀ (by norm_num) (half_le_root hr) 2
  calc
    scale r ≤ 1 + root r ^ 4 := by
      rw [root_four hr]
      exact add_le_add le_rfl (log_le_log (by positivity) (by linarith only [hr']))
    _ ≤ (root r + 1)^4 := by
      linarith only [ht, sq_nonneg (root r), pow_nonneg ht 3]
    _ ≤ exp (root r)^4 := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
    _ ≤ level r := by
      rw [← exp_nat_mul,level,exp_le_exp]
      push_cast
      linarith only [ht,mul_le_mul_of_nonneg_right h₂ ht]

lemma rank_le_pow (hr : 0 < r) {d : ℕ} (hd : root r ≤ 2 * 10^11 * (d:ℝ)) :
    (r:ℝ) ≤ level r ^ d := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have h : log (r:ℝ) ≤ root r ^ 4 := by
    rw [root_four hr]
    exact log_le_log hr' (by linarith only [hr'])
  rw [level,← exp_nat_mul,← log_le_iff_le_exp hr']
  linarith only [h,mul_le_mul_of_nonneg_right hd (pow_nonneg (root_nonneg hr) 3)]

lemma log_level (hr : 0 < r) {d : ℕ} (hd : (d:ℝ) ≤ root r / 10^11) :
    10^15 * (10^9 * (d:ℝ))^3 ≤ log (level r) := by
  rw [level, log_exp]
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hd 3, pow_nonneg (root_nonneg hr) 3]

theorem threshold (hi : Inverse) (hr : 0 < r) : Threshold r (level r ^ 500) := by
  let d := ⌊root r / 10^11⌋₊
  have ht := root_nonneg hr
  have hd : (d:ℝ) ≤ root r / 10^11 := Nat.floor_le (by positivity)
  have hd' : root r / 10^11 < (d:ℝ) + 1 := Nat.lt_floor_add_one _
  have hk := level_one hr
  intro G A _ _ _ _ P f hf hn
  refine le_trans ?_ (show level r ≤ level r ^ 500 by
    simpa using pow_le_pow_right₀ hk (by decide : 1 ≤ 500))
  by_cases hp : 1 ≤ d
  · have hp' : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr hp
    exact hi G A P f r d _ hf hp hk (log_level hr hd)
      (rank_le_pow hr (by linarith only [hd',hp'])) hn
  have h₀ : d = 0 := by omega
  rw [h₀,Nat.cast_zero] at hd'
  have h₁ : (r:ℝ) ≤ level r ^ 1 := rank_le_pow hr (by push_cast; linarith only [hd'])
  rw [pow_one] at h₁
  exact (P.magnitude_le_rank f).trans ((Nat.cast_le.mpr hf).trans h₁)

end LogRank.Solvable.High
