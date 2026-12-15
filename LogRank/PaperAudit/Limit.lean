module
public import LogRank.ScaleAsymptotic.Main

/-! The scalar upper bound itself is larger than every exp((log r)^b)
for fixed 0 < b < 1. This makes no lower-bound claim about protocols. -/
@[expose] public section
noncomputable section
namespace LogRank.PaperAudit
open Filter Real Asymptotics
open scoped Topology

variable {C c b : ℝ}

theorem exponent_lower (hC : 0 < C) (hb : b < 1) :
    ∀ᶠ r : ℝ in atTop, 2*(log r)^b ≤
      C * log (2+r) * exp (-c * √(log (2 + log (2+r)))) := by
  let ρ := (1-b)/2
  have hρ : 0 < ρ := by unfold ρ; linarith
  have ht := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (4:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    ht.eventually (eventually_ge_atTop (2*c^2/ρ^2)),
    ht.eventually (eventually_ge_atTop ((log 2 - log C)/ρ))] with r hr hl h₁ h₂
  let v := log (log r)
  let u := √(log (2+log (2+r)))
  have hp : 0 < r := by linarith
  have hq : 0 < log r := by linarith
  have hv : 0 < v := log_pos (by linarith)
  have h₃ : log (2+r) ≤ 2*log r := by
    rw [two_mul,← log_mul hp.ne' hp.ne']
    exact log_le_log (by positivity) (by nlinarith)
  have h₄ : log r ≤ log (2+r) := log_le_log hp (by linarith)
  have h₅ : u^2 ≤ 2*v := by
    unfold u v
    rw [sq_sqrt (log_nonneg (by linarith)),two_mul,← log_mul hq.ne' hq.ne']
    exact log_le_log (by linarith) (by nlinarith)
  have h₆ : 2*c^2 ≤ v * ρ^2 := (div_le_iff₀ (by positivity)).mp h₁
  have h₇ : log 2 - log C ≤ v*ρ := (div_le_iff₀ hρ).mp h₂
  have h₈ : c*u ≤ ρ*v := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left h₅ (sq_nonneg c),
      mul_le_mul_of_nonneg_right h₆ hv.le]
  have h₉ : log 2 + v*b ≤ log C + v + -c*u := by
    unfold ρ at h₇ h₈
    linarith only [h₇,h₈]
  have he := exp_le_exp.mpr h₉
  unfold v at he
  rw [exp_add,exp_log (by norm_num),exp_add,exp_add,exp_log hC,exp_log hq] at he
  rw [rpow_def_of_pos hq]
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ hC.le) (exp_pos _).le)



theorem rate_limitation (hC : 0 < C) (c : ℝ) (hb₀ : 0 < b) (hb : b < 1) :
    (fun r : ℝ => exp ((log r)^b)) =o[atTop] scaleRate C c := by
  refine (isLittleO_iff_tendsto fun r h => ((exp_pos _).ne' h).elim).mpr ?_
  have ht : Tendsto (fun r : ℝ => exp (-((log r)^b))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop hb₀).comp tendsto_log_atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun _ => div_nonneg (exp_pos _).le (exp_pos _).le
  filter_upwards [exponent_lower (c := c) hC hb] with r hr
  change exp ((log r)^b) / scaleRate C c r ≤ exp (-((log r)^b))
  rw [scaleRate,← exp_sub,exp_le_exp]
  linarith only [hr]



theorem polylog_limitation (hC : 0 < C) (c A : ℝ) :
    (fun r : ℝ => (log r)^A) =o[atTop] scaleRate C c := by
  apply IsLittleO.trans _ (rate_limitation hC c (b := 1/2) (by norm_num) (by norm_num))
  refine (isLittleO_iff_tendsto fun r h => ((exp_pos _).ne' h).elim).mpr ?_
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*A) 1 (by norm_num)).comp
    (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  change (√(log r))^(2*A)*exp (-1*√(log r)) = (log r)^A / exp ((log r)^(1/2:ℝ))
  rw [← rpow_div_two_eq_sqrt _ (log_nonneg hr),show 2*A/2 = A by ring,
    neg_one_mul,exp_neg,div_eq_mul_inv,Real.sqrt_eq_rpow]

theorem shifted_limitation (hC : 0 < C) (c : ℝ) (k : ℕ) :
    (fun r : ℝ => (log (2+r))^k) =o[atTop] scaleRate C c := by
  apply IsBigO.trans_isLittleO _ (polylog_limitation hC c k)
  refine IsBigO.of_bound ((2:ℝ)^k) ?_
  filter_upwards [eventually_ge_atTop (4:ℝ)] with r hr
  have hp : 0 < r := by linarith
  have hl := Real.log_nonneg (show 1 ≤ r by linarith)
  have hm := Real.log_nonneg (show 1 ≤ 2+r by linarith)
  have h : log (2+r) ≤ 2 * log r := by
    rw [two_mul,← log_mul hp.ne' hp.ne']
    exact log_le_log (by positivity) (by nlinarith)
  change ‖log (2+r)^k‖ ≤ (2:ℝ)^k * ‖(log r)^(k:ℝ)‖
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    ← mul_pow]
  exact pow_le_pow_left₀ hm h k

#print axioms rate_limitation
#print axioms polylog_limitation
#print axioms shifted_limitation

end LogRank.PaperAudit
