module
public import LogRank.Array.Spec
public import LogRank.Array.Window
public import LogRank.Stretched.Array

/-! Taking the square root of the scale pays for the change of law.
The cubic estimate covers the upper tail of the parameter range. -/
public section
namespace LogRank
open Real

theorem quadratic_threshold (d D : ℕ) (hd : 1 ≤ d) (hD : D = 10^11*d)
    (K : ℝ) (hk : 1 ≤ K) (hl : 10^16*(D:ℝ)^2 ≤ log K) :
    Threshold d K (exp (-10^6*(D:ℝ)^2)) := by
  have hp := zero_lt_one.trans_le hk
  let D' := 10^11*(2*d)
  have he : (D':ℝ) = 2*D := by unfold D'; rw [hD]; push_cast; ring
  have hv : (D:ℝ) = 100 * ((10^9*d:ℕ):ℝ) := by rw [hD]; push_cast; ring
  intro A _ _ a S hsum hsup hcard hnf
  by_cases hh : log (√K) ≤ 10^20*(D':ℝ)^3
  · have ht : 10^15*(D':ℝ)^2 ≤ log (√K) := by
      rw [he,log_sqrt hp.le]
      linarith only [hl,sq_nonneg (D:ℝ)]
    have hc : (S.card:ℝ) ≤ √K ^ (2*d) := by rw [pow_mul,sq_sqrt hp.le]; exact hcard
    have hm : 1 ≤ √K := one_le_sqrt.mpr hk
    refine le_trans ?_ (Scalar.window (d := 2*d) (by omega) (D := D') rfl hm ht hh
      a S hsum hsup hc (by rwa [sq_sqrt hp.le]))
    rw [he,exp_le_exp]
    linarith only [sq_nonneg (D:ℝ)]
  have ho : 10^15*((10^9*d:ℕ):ℝ)^3 ≤ log K := by
    rw [he,log_sqrt hp.le,hv] at hh
    refine le_trans ?_ (show 2 * (10^20 * (2 * (100 * ((10^9*d:ℕ):ℝ)))^3) ≤ log K by
      rw [mul_comm]
      exact ((lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp (lt_of_not_ge hh)).le)
    rw [mul_pow, mul_pow 100, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  refine le_trans ?_ (stretched_threshold d _ hd rfl K hk ho A a S hsum hsup hcard hnf)
  rw [hv,exp_le_exp]
  linarith only [sq_nonneg ((10^9*d:ℕ):ℝ)]

theorem quadratic_array_inverse : QuadraticArrayInverse := by
  intro d hd D K hk hl
  exact array_of_threshold hk (quadratic_threshold _ D
    (Nat.ceil_pos.mpr (by linarith)) rfl K hk hl)

end LogRank
