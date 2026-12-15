module
public import LogRank.ScaleStep.Fit

/-! Enlarging the actual fit to the common width and partial coefficient bounds. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleStep
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {b : Step} {s : Stage} {G X V F H U R B P S d e t z a x y u v : ℝ}
  {n m p q : ℕ}

namespace Frame
variable (h : Frame b G X V F H)
include h

lemma fit_mul (hx : 0 ≤ x) : exp (11*X)*(exp G*x) ≤ exp (15*X)*x := by
  rw [← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by linarith only [h.amplification,h.large])) hx

theorem corrects : Corrects b.p b.q b.d b.e b.z b.start.P b.start.S b.M
    h.work.d₀ h.work.e₀ h.work.P₀ h.work.S₀ h.work.τ (b.s.K^(12*base)) := by
  have hx : 3*X ≤ H := by linarith only [h.xh,h.xpos]
  have hf := h.fit_budget.ready h.reserves hx
  have hr := h.reserves.reg_size (by norm_num [base] : 0 < 10*base)
    (by norm_num [base] : 11*base ≤ 1)
    (by linarith only [alpha_rate b.s,b.s.hα])
    (by norm_num : (0:ℝ) ≤ 1) (by linarith only [h.reserves.large])
  have hh : Corrects b.p b.q b.d b.e b.z b.start.P b.start.S b.M
      (exp (11*X)*h.weak.d) (exp (11*X)*h.weak.e) (exp G*h.weak.P) (h.weak.S*exp (11*X))
      (b.M*(2*√(exp (-4*G)))) (b.s.K^(11*base)+(log 2+b.s.K^(5*base))) :=
    h.fit_plan.corrects hf (norm_floor b) hr
  have hp : exp G*h.weak.P ≤ h.work.P₀ := by
    change exp G*(exp G*b.start.P) ≤ exp (5*G)*b.start.P
    rw [← mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [h.gpos]))
      (zero_le_one.trans b.start.hP)
  have hs : h.weak.S*exp (11*X) ≤ h.work.S₀ := by
    rw [mul_comm]
    exact h.fit_mul (zero_le_one.trans b.start.hS)
  intro Y U H' Z _ _ _ _ μ u v A c hu hv hz hy hg ha hi
  exact hh.mono (h.fit_mul (zero_le_one.trans (d_bound b)))
    (h.fit_mul (zero_le_one.trans (t_bound b))) hp
    (mul_nonneg (zero_le_one.trans h.weak.hS) (exp_pos _).le)
    hs h.fit_err h.reserves.correction_cost hu hv hz hy hg ha hi

end Frame

end LogRank.ScaleStep
