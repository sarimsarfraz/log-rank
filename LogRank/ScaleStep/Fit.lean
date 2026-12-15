module
public import LogRank.ScaleStep.Raw

/-! Fitting the first dictionary at the required relative accuracy. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleStep
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {b : Step} {s : Stage} {G X V F H U R B P S d e t z a x y u v : ℝ}
  {n m p q : ℕ}

lemma sqrt_exp (x : ℝ) : √(exp x) = exp (x/2) := by
  rw [sqrt_eq_rpow,← exp_mul]
  congr 1
  ring

lemma norm_floor (b : Step) : 2*multiplier b.s.C b.s.D (10*base) ≤ b.M := by
  have ha : b.s.a ≤ 10*base := by linarith only [b.s.ha0,b.s.ha1]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  exact exp_le_exp.mpr (div_le_div_of_nonneg_left
    (mul_nonneg (zero_le_one.trans b.s.hc) (by linarith only [b.s.hd])) b.s.ha0 ha)

namespace Frame
variable (h : Frame b G X V F H)
include h

lemma fit_budget : FitBudget b.s h.weak b.p (exp F) (exp (-4*G)) F G X := by
  have hp : Major h.weak.P (G+X/2) := (Major.exp_self G).mul h.coeff
  have hh := h.large
  have ha := h.amplification
  refine ⟨by linarith,exp_pos _,exp_le_one_iff.mpr (by linarith),
    (major_inv_exp _).mono (by linarith),hp.mono (by linarith),h.raw_bound,
    Major.exp_self _,by linarith,by linarith,h.weak_cost⟩

lemma fit_plan : WeakPlan b.s h.weak b.p b.d b.e b.z b.start.P b.start.S b.M
    b.t (exp F) (fraction h.weak (exp (-4*G))) (correlation h.weak (exp (-4*G)) G) := by
  have ht := zero_lt_one.trans_le (t_bound b)
  have hf := h.fit_budget
  have hi := hf.inv_corr.mono (show 3*X ≤ H by linarith only [h.xh,h.xpos])
  have hh : 2*b.t ≤ h.weak.e := mul_le_mul_of_nonneg_right
    (show 2 ≤ exp G by linarith only [h.large,add_one_le_exp G]) ht.le
  exact h.reserves.plan (p_one b) h.ph (d_bound b) (e_bound b) (z_bound b)
    b.start.hP b.start.hS (bound_one b) ht (spread b) h.high_dim h.raw_bound
    ((Major.exp_self F).mono h.fh) hf.upper hf.good hi hf.small
    h.twice_d h.twice_e (h.product_dim (zero_le_one.trans (e_bound b)) h.dim_e)
    (h.product_dim (zero_le_one.trans (z_bound b)) (z_le b)) h.double_raw h.norm_raw
    hf.keep_cost le_rfl (h.response_width (d_bound b)) hh h.response_cap
    (h.response_slope (zero_le_one.trans b.start.hS)) h.project

lemma fit_err : b.M*(2*√(exp (-4*G))) ≤ h.work.τ := by
  rw [sqrt_exp]
  exact (h.norm.mul (Major.two.mul (Major.exp_self _))).mono
    (show G/500+(1+ -4*G/2) ≤ -G by linarith only [h.large]) |>.le

end Frame

end LogRank.ScaleStep
