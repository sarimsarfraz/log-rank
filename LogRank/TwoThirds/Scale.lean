module
public import LogRank.Solvable.High.Descent
public import LogRank.TwoThirds.InverseSpec
public import LogRank.TwoThirdsSpec

/-!
# A uniform choice of parameters

Write t = log(2r)^(1/3). Take d = floor(t/10^13) and
K = exp(2·10^13 t²). If d = 0 the rank itself is at most K,
so the same bound holds without invoking the inverse estimate.
-/
@[expose] public section
noncomputable section
namespace LogRank.TwoThirds
open Solvable.High
open GroupEntropy GroupEntropy.Table Real
open scoped Classical

def root (r : ℕ) : ℝ := log (2 * (r:ℝ)) ^ (1/3:ℝ)

def level (r : ℕ) : ℝ := exp (2 * 10^13 * root r ^ 2)

variable {r : ℕ}

lemma half_le_log (hr : 0 < r) : 1/2 ≤ log (2 * (r:ℝ)) := by
  have hr' : 1 ≤ (r:ℝ) := Nat.one_le_cast.mpr hr
  exact GroupEntropy.half_le_log_two.trans (log_le_log (by norm_num) (by linarith only [hr']))

lemma root_nonneg (hr : 0 < r) : 0 ≤ root r :=
  rpow_nonneg (by linarith only [half_le_log hr]) _

lemma root_three (hr : 0 < r) : root r ^ 3 = log (2 * (r:ℝ)) := by
  have ht := half_le_log hr
  unfold root
  rw [← rpow_mul_natCast (by linarith only [ht])]
  norm_num

lemma root_two (hr : 0 < r) : root r ^ 2 = log (2 * (r:ℝ)) ^ (2/3:ℝ) := by
  have ht := half_le_log hr
  unfold root
  rw [← rpow_mul_natCast (by linarith only [ht])]
  congr 1
  norm_num

lemma half_le_root (hr : 0 < r) : 1/2 ≤ root r := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (root_nonneg hr)
  rw [root_three hr]
  linarith only [half_le_log hr]

lemma level_large (hr : 0 < r) : 1390 ≤ level r := by
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [pow_le_pow_left₀ (by norm_num) (half_le_root hr) 2]

lemma level_one (hr : 0 < r) : 1 ≤ level r := by linarith only [level_large hr]

lemma scale_le_level (hr : 0 < r) : scale r ≤ level r := by
  have hr' : 1 ≤ (r:ℝ) := Nat.one_le_cast.mpr hr
  have ht := root_nonneg hr
  have h₂ := half_le_root hr
  calc
    scale r ≤ 1 + root r ^ 3 := by
      rw [root_three hr]
      exact add_le_add le_rfl (log_le_log (by positivity) (by linarith only [hr']))
    _ ≤ (root r + 1)^3 := by
      linarith only [ht, sq_nonneg (root r), pow_nonneg ht 2]
    _ ≤ exp (root r)^3 := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
    _ ≤ level r := by
      rw [← exp_nat_mul,level,exp_le_exp]
      push_cast
      linarith only [ht,mul_le_mul_of_nonneg_right h₂ ht]

lemma rank_le_pow (hr : 0 < r) {d : ℕ} (hd : root r ≤ 2 * 10^13 * (d:ℝ)) :
    (r:ℝ) ≤ level r ^ d := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have h : log (r:ℝ) ≤ root r ^ 3 := by
    rw [root_three hr]
    exact log_le_log hr' (by linarith only [hr'])
  rw [level,← exp_nat_mul,← log_le_iff_le_exp hr']
  linarith only [h,mul_le_mul_of_nonneg_right hd (pow_nonneg (root_nonneg hr) 2)]

lemma log_level (hr : 0 < r) {d : ℕ} (hd : (d:ℝ) ≤ root r / 10^13) :
    10^15 * (10^11 * (d:ℝ))^2 ≤ log (level r) := by
  rw [level, log_exp]
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2, pow_nonneg (root_nonneg hr) 2]

lemma log_level_upper (hr : 0 < r) {d : ℕ} (hd : root r ≤ 2 * 10^13 * (d:ℝ)) :
    log (level r) ≤ 10^20 * (10^11 * (d:ℝ))^2 := by
  rw [level, log_exp]
  linarith only [pow_le_pow_left₀ (root_nonneg hr) hd 2, sq_nonneg (d:ℝ)]

theorem threshold (hi : Inverse) (hr : 0 < r) : Threshold r (level r ^ 501) := by
  let d := ⌊root r / 10^13⌋₊
  have ht := root_nonneg hr
  have hd : (d:ℝ) ≤ root r / 10^13 := Nat.floor_le (by positivity)
  have hd' : root r / 10^13 < (d:ℝ) + 1 := Nat.lt_floor_add_one _
  have hk := level_one hr
  intro G A _ _ _ _ P f hf hn
  refine le_trans ?_ (show level r ≤ level r ^ 501 by
    simpa using pow_le_pow_right₀ hk (by decide : 1 ≤ 501))
  by_cases hp : 1 ≤ d
  · have hp' : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr hp
    have hd'' : root r ≤ 2 * 10^13 * (d:ℝ) := by linarith only [hd',hp']
    exact hi G A P f r d _ hf hp hk (log_level hr hd)
      (log_level_upper hr hd'') (rank_le_pow hr hd'') hn
  have h₀ : d = 0 := by omega
  rw [h₀,Nat.cast_zero] at hd'
  have h₁ : (r:ℝ) ≤ level r ^ 1 := rank_le_pow hr (by push_cast; linarith only [hd'])
  rw [pow_one] at h₁
  exact (P.magnitude_le_rank f).trans ((Nat.cast_le.mpr hf).trans h₁)

lemma cost_le (hr : 0 < r) :
    1390 * (level r ^ 501)^3 * scale r ^ 6 ≤ exp (10^17 * log (2*(r:ℝ)) ^ (2/3:ℝ)) := by
  have hk := level_one hr
  have hk' := zero_lt_one.trans_le hk
  have hl := scale_pos r
  calc
    _ ≤ level r * (level r ^ 501)^3 * level r ^ 6 := by
      have hc := level_large hr
      have hs := scale_le_level hr
      gcongr
    _ = level r ^ (501*3+1+6) := by rw [← pow_mul, ← pow_succ', ← pow_add]
    _ ≤ level r ^ 5000 := pow_le_pow_right₀ hk (by decide)
    _ = _ := by
      rw [level,← exp_nat_mul,← root_two hr]
      congr 1
      push_cast
      ring

lemma coset_cost_le (hr : 0 < r) :
    346 * (level r ^ 501)^3 * scale r ^ 5 ≤ exp (10^17 * log (2*(r:ℝ)) ^ (2/3:ℝ)) := by
  refine le_trans ?_ (cost_le hr)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num)
      (pow_nonneg (pow_nonneg (zero_le_one.trans (level_one hr)) 501) 3))
    (pow_le_pow_right₀ (one_le_scale _) (by decide)) (pow_nonneg (scale_pos _).le 5)
    (by have := level_one hr; positivity)

end LogRank.TwoThirds
