module
public import LogRank.ScaleSpec
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic comparisons of the scale rate

Set t = √(log (log r)). The gain in the exponent comes from
t^(2A) exp(−ct) → 0. To compare the rates themselves, first halve
the target exponent, then bound exp(−u) by 1/u on positive arguments.
-/
@[expose] public section
noncomputable section
namespace LogRank.ScaleAsymptotic
open Filter Real Asymptotics
open scoped Topology

variable {C c ε : ℝ}

lemma unshifted (hC : 0 < C) (hc : 0 < c) {r : ℝ} (hr : 4 ≤ r) :
    scaleRate C c r ≤ exp (2*C*log r*exp (-c*√(log (log r)))) := by
  have hr' : 0 < r := by linarith
  have hlog : 0 < log r := log_pos (by linarith)
  have hu : log (2+r) ≤ 2*log r := by
    rw [two_mul,← log_mul hr'.ne' hr'.ne']
    exact log_le_log (by positivity) (by nlinarith)
  have hv : log (log r) ≤ log (2+log (2+r)) :=
    log_le_log hlog ((log_le_log hr' (by linarith : r ≤ 2+r)).trans
      (le_add_of_nonneg_left (by norm_num)))
  apply Real.exp_le_exp.mpr
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  · linarith only [mul_le_mul_of_nonneg_left hu hC.le]
  · exact mul_le_mul_of_nonpos_left (sqrt_le_sqrt hv) (by linarith)

/-- The improvement holds for every real exponent and every positive
multiplier in the exponent of the comparison function. -/
theorem eventual_gain (hC : 0 < C) (hc : 0 < c) (A : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, scaleRate C c r < r^(ε/(log (log r))^A) := by
  have hx : Tendsto (fun r : ℝ => √(log (log r))) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*A) c hc).comp hx
  filter_upwards [eventually_ge_atTop (4:ℝ),
    tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    h.eventually_lt_const (show 0 < ε/(2*C) by positivity)] with r hr h₁ h₂
  apply lt_of_le_of_lt (unshifted hC hc hr)
  have h₃ : 0 < log r := by linarith
  have h₄ : 0 < log (log r) := log_pos h₁
  change (√(log (log r)))^(2*A) * exp (-c*√(log (log r))) < ε/(2*C) at h₂
  rw [← rpow_div_two_eq_sqrt _ h₄.le,show 2*A/2 = A by ring,lt_div_iff₀ (by positivity)] at h₂
  rw [rpow_def_of_pos (show 0 < r by linarith), exp_lt_exp,← mul_div_assoc,
    lt_div_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_left h₂ h₃]

/-- Even the ratio of the two rates tends to zero. -/
theorem ratio_tends_to_zero (hC : 0 < C) (hc : 0 < c) (A : ℝ) (hε : 0 < ε) :
    Tendsto (fun r : ℝ => scaleRate C c r / r^(ε/(log (log r))^A)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun r : ℝ =>
      2/ε * ((log (log r))^A * exp (-1*log (log r)))) atTop (𝓝 0) := by
    have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A 1 (by norm_num)).comp
      (tendsto_log_atTop.comp tendsto_log_atTop)).const_mul (2/ε)
    rw [mul_zero] at ht
    exact ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    unfold scaleRate
    positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    eventual_gain hC hc A (show 0 < ε/2 by positivity)] with r hr hl hg
  have hr' : 0 < log r := by linarith
  have ht : 0 < log (log r) := log_pos hl
  have hp : 0 < (log (log r))^A := by positivity
  apply (div_le_div_of_nonneg_right hg.le (by positivity : 0 ≤ r^(ε/(log (log r))^A))).trans
  rw [rpow_def_of_pos hr,rpow_def_of_pos hr,← exp_sub,neg_one_mul,exp_neg,exp_log hr']
  let u := log r * (ε/2/(log (log r))^A)
  have hu : 0 < u := by unfold u; positivity
  rw [show log r * (ε/2/(log (log r))^A)-log r*(ε/(log (log r))^A) = -u by unfold u; ring,
    exp_neg]
  have he : u ≤ exp u := by linarith only [Real.add_one_le_exp u]
  refine (inv_anti₀ hu he).trans_eq ?_
  unfold u
  field_simp

/-- The same comparison using Mathlib's little-o notation. -/
theorem rate_isLittleO (hC : 0 < C) (hc : 0 < c) (A : ℝ) (hε : 0 < ε) :
    scaleRate C c =o[atTop] fun r : ℝ => r^(ε/(log (log r))^A) := by
  refine (isLittleO_iff_tendsto' ?_).mpr (ratio_tends_to_zero hC hc A hε)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact fun he => ((rpow_pos_of_pos hr _).ne' he).elim

end LogRank.ScaleAsymptotic
