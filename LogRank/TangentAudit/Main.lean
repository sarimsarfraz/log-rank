module
public import LogRank.TangentAudit.Equivalence
public import LogRank.PaperAudit.Limit

/-! Strict comparison with the scale bound and the residual gap to polylogarithms. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentAudit
open Matrix Finset Real Filter Asymptotics PaperAudit ScaleAsymptotic
open scoped Classical Topology

variable {C c : ℝ}

theorem stronger (hC : 0 < C) (hc : 0 < c) (hc' : c < 1)
    {A : ℝ} (hA : 0 < A) (a : ℝ) :
    tangentRate C c =o[atTop] scaleRate A a := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound' ?_)
    (PaperAudit.rate_limitation hA a (b := 1-c/2) (by linarith) (by linarith))
  have ht := (tendsto_rpow_atTop (show 0 < c/2 by positivity)).comp tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (4:ℝ),ht.eventually
    (eventually_ge_atTop (C * 2^(1-c)))] with r hr h
  change C * 2^(1-c) ≤ (log r)^(c/2) at h
  have hp : 0 < r := by linarith
  have hl := log_pos (by linarith : 1 < r)
  have hm := log_nonneg (by linarith : 1 ≤ 2+r)
  have hk : log (2+r) ≤ 2 * log r := by
    rw [two_mul,← log_mul hp.ne' hp.ne']
    exact log_le_log (by positivity) (by nlinarith)
  change ‖exp (C * (log (2+r))^(1-c))‖ ≤ ‖exp ((log r)^(1-c/2))‖
  rw [Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm hk (sub_nonneg.mpr hc'.le)) hC.le).trans ?_
  rw [Real.mul_rpow (by norm_num) hl.le,← mul_assoc,
    show 1-c/2 = c/2+(1-c) by ring,Real.rpow_add hl]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem polylog (hC : 0 < C) (hc : c < 1) (A : ℝ) :
    (fun r : ℝ => (log (2+r))^A) =o[atTop] tangentRate C c := by
  refine (isLittleO_iff_tendsto fun _ h => ((exp_pos _).ne' h).elim).mpr ?_
  have hp : 0 < 1-c := by linarith
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A/(1-c)) C hC).comp
    ((tendsto_rpow_atTop hp).comp
      (tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop (2:ℝ) tendsto_id)))
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  change ((log (2+r))^(1-c))^(A/(1-c)) * exp (-C * (log (2+r))^(1-c)) =
    (log (2+r))^A / tangentRate C c r
  rw [← Real.rpow_mul (log_nonneg (by linarith : 1 ≤ 2+r)),mul_div_cancel₀ _ hp.ne',
    neg_mul,exp_neg,div_eq_mul_inv,tangentRate]

theorem improvement (h : TangentBound) {A ε : ℝ} (hA : 0 < A) (a : ℝ) (hε : 0 < ε) :
    EventuallyBelow (fun r => ε * scaleRate A a r) := by
  obtain ⟨C,c,hC,hc,hc',h⟩ := h
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((stronger hC hc hc' hA a).def (show 0 < ε/2 by positivity))
  refine ⟨max 4 R,le_max_left _ _,?_⟩
  intro X Y _ _ g hg f r hr
  obtain ⟨n,hn,hn'⟩ := (h g hg f).1
  have hv := hR r ((le_max_right _ _).trans hr)
  have hp : 0 < scaleRate A a r := exp_pos _
  rw [Real.norm_of_nonneg (show 0 ≤ tangentRate C c r from (exp_pos _).le),
    Real.norm_of_nonneg hp.le] at hv
  have hu := hn'.trans_lt (hv.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hp))
  exact ⟨⟨n,hn,hu⟩,hn.joint hu.le⟩

end LogRank.TangentAudit
