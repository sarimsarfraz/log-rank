module
public import LogRank.ChartSpec
public import LogRank.TwoThirds.Scale

/-! A polynomial change of dimension preserves the exponent two thirds. -/
@[expose] public section
noncomputable section
namespace LogRank.Charts
open Finset Matrix Module
open scoped Classical

open Real

lemma distort {y x : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) {c : ℝ} (hc : 1 ≤ c)
    (h : y ≤ c * x) : y^(2/3:ℝ) ≤ c * x^(2/3:ℝ) := by
  apply (rpow_le_rpow hy h (by norm_num : (0:ℝ) ≤ 2/3)).trans
  rw [mul_rpow (zero_le_one.trans hc) hx]
  exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le hc (by norm_num)) (by positivity)

def constant (C : ℕ) : ℝ := 10^18 * (C + 1 : ℝ)

lemma constant_one (C : ℕ) : 1 ≤ constant C := by
  unfold constant
  linarith only [Nat.cast_nonneg (α := ℝ) C]

lemma cost (C : ℕ) {r d : ℕ} (hd : 0 < d) (hr : d ≤ r) :
    max (((1 + log (2*(d:ℝ)))^C)^218)
      (twoThirdsCost ((2*d)^C * (2*d)^C)) ≤
      exp (constant C * log (2*(r:ℝ))^(2/3:ℝ)) := by
  let x := log (2*(r:ℝ))
  let y := log (2*(d:ℝ))
  have h₀ : 1/2 ≤ y := TwoThirds.half_le_log hd
  have hy : 0 ≤ y := by linarith
  have h : y ≤ x := log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 hr)
  have hx : 0 ≤ x := hy.trans h
  have hp : 0 ≤ x^(2/3:ℝ) := by positivity
  have hc : 0 ≤ (C:ℝ) := by positivity
  apply max_le
  · change ((1+y)^C)^218 ≤ exp (constant C*x^(2/3:ℝ))
    rw [← log_le_iff_le_exp (by positivity),log_pow,log_pow]
    have h₁ : log (1+y) ≤ 5*x^(2/3:ℝ) := by
      have he := log_le_rpow_div (x := 1+y) (by positivity) (by norm_num : (0:ℝ) < 2/3)
      linarith only [he,hp,distort (by positivity : 0 ≤ 1+y) hx
        (show (1:ℝ) ≤ 3 by norm_num) (by linarith only [h₀,h])]
    unfold constant
    push_cast
    linarith only [hp,mul_le_mul_of_nonneg_left h₁ hc,mul_nonneg hc hp]
  unfold twoThirdsCost
  rw [exp_le_exp]
  push_cast
  have h₂ : log (2*((2*(d:ℝ))^C*(2*(d:ℝ))^C)) ≤ (2*C+1:ℝ)*x := by
    rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    have ht : log 2 ≤ y := log_le_log (by norm_num) (by
      linarith only [(Nat.one_le_cast.mpr hd : 1 ≤ (d:ℝ))])
    change log 2 + ((C:ℝ)*y + (C:ℝ)*y) ≤ _
    linarith only [ht,h,mul_le_mul_of_nonneg_left h hc]
  have h₃ : 0 ≤ log (2*((2*(d:ℝ))^C*(2*(d:ℝ))^C)) := by
    rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    exact add_nonneg (log_nonneg (by norm_num)) (add_nonneg (mul_nonneg hc hy) (mul_nonneg hc hy))
  have hh := distort h₃ hx (by linarith only [hc] : (1:ℝ) ≤ 2*C+1) h₂
  change _ ≤ constant C * x^(2/3:ℝ)
  unfold constant
  linarith only [hh,hp,mul_nonneg hc hp]

end LogRank.Charts
