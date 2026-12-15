module
public import LogRank.ScaleNumbers.Expense
public import LogRank.ScaleModel.NumericStep

/-! A uniform logarithmic threshold for all estimates within a step. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNumbers
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts

variable {K D B U V L P S R W M C ξ θ δ ε N r t z d e c b a u v x y : ℝ} {p q m n : ℕ}
variable {s : Stage} {H : ℝ}

/-- The same dimension and the same rate are used throughout one pass.
The scale H also bounds the logarithms of the raw norms and accuracies. -/
structure Reserves (s : Stage) (H : ℝ) : Prop where
  large : 100 ≤ H
  dim : s.D ≤ H
  rate : 1/s.α ≤ H
  xi : 1/s.ξ ≤ H
  logM : s.C*(s.D+1)/s.a ≤ H
  extra : 1000000*H ≤ log s.K*s.α
  regular : (2000*H)^s.J ≤ log s.K
  cut : (2000*H)^s.L ≤ log s.K

lemma alpha_rate (s : Stage) : 100000000000 * s.α ≤ base := by
  have h := s.ha1
  unfold Stage.a gaugeRate at h
  linarith only [h]

lemma alpha_small (s : Stage) : s.α ≤ 1 := by
  have h := alpha_rate s
  norm_num [base] at h
  linarith only [h]

lemma pow_pos' (s : Stage) (r : ℝ) : 0 < s.K^r := rpow_pos_of_pos s.hk0 _

namespace Reserves
variable (h : Reserves s H)
include h

lemma pos : 0 < H := by linarith only [h.large]

lemma enough (hr : s.α ≤ r) : 1000000*H ≤ log s.K*r :=
  h.extra.trans (mul_le_mul_of_nonneg_left hr (log_nonneg s.hk'))

lemma log_size : 1000000*H ≤ log s.K := by simpa using h.enough (alpha_small s)

lemma inv_rate (hr : s.α ≤ r) : 1/r ≤ H :=
  (one_div_le_one_div_of_le s.hα hr).trans h.rate

lemma inv_a : 1/s.a ≤ H :=
  h.inv_rate (by unfold Stage.a gaugeRate; linarith only [s.hα])

lemma multiplier_le (hr : s.a ≤ r) : Major (multiplier s.C s.D r) H := by
  apply (Major.exp_self _).mono
  exact le_trans (div_le_div_of_nonneg_left
    (mul_nonneg (by linarith only [s.hc]) (by linarith only [s.hd])) s.ha0 hr) h.logM

lemma main : Major s.M H := h.multiplier_le le_rfl

lemma bound : Major s.bound (2*H) :=
  (Major.two.mul h.main).mono (by linarith only [h.large])

lemma for_reg (hx : 0 ≤ x) (hu : x ≤ 2000*H) : x^s.J ≤ log s.K :=
  (pow_le_pow_left₀ hx hu s.J).trans h.regular

lemma for_cut (hx : 0 ≤ x) (hu : x ≤ 2000*H) : x^s.L ≤ log s.K :=
  (pow_le_pow_left₀ hx hu s.L).trans h.cut

lemma for_rate (hr : s.α ≤ r) : 192/r ≤ log s.K := by
  rw [show (192:ℝ)/r = 192*(1/r) by ring]
  linarith only [h.inv_rate hr,h.log_size,h.large]

lemma reg_size (ha : 0 < a) (hb : b ≤ 1) (hgap : s.α ≤ b-a)
    (hx : 0 ≤ x) (hx' : x ≤ H) : s.RegSize a b x := by
  have hpos : a < b := by linarith only [hgap,s.hα]
  have hd := s.hd
  refine ⟨s.hk,s.hd,ha,hpos,hb,h.for_reg ?_ ?_⟩
  · exact add_nonneg (add_nonneg (add_nonneg (by norm_num)
      (log_nonneg (by linarith))) (log_nonneg (by linarith))) (by positivity)
  · linarith only [h.large,h.dim,h.inv_rate hgap,hx',
      log_le_sub_one_of_pos (show 0 < 2+x by linarith),
      log_le_sub_one_of_pos (show 0 < 2*s.D by linarith)]

end Reserves

end LogRank.ScaleNumbers
