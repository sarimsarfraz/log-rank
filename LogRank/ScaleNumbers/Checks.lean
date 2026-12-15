module
public import LogRank.ScaleNumbers.Compress
public import LogRank.ScaleModel.ReplaceSpec
public import LogRank.ScaleModel.PassSpec

/-! Uniform thresholds for regularization, relative comparison and cut extraction. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNumbers
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts

variable {K D B U V L P S R W M C ξ θ δ ε N r t z d e c b a u v x y : ℝ} {p q m n : ℕ}
variable {s : Stage} {H : ℝ}

lemma alpha_final (s : Stage) : 100*s.α ≤ finalRate := by
  unfold finalRate
  linarith only [s.hα,alpha_rate s]

lemma alpha_gauge (s : Stage) : s.α ≤ s.a := by
  unfold Stage.a gaugeRate
  linarith only [s.hα]

namespace Reserves
variable (h : Reserves s H)
include h

lemma reg (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (hg : 1/(b-a) ≤ H)
    (hx : 0 ≤ x) (hx' : log (2+x) ≤ 100*H) : s.RegSize a b x := by
  have hd := s.hd
  refine ⟨s.hk,s.hd,ha,hab,hb,h.for_reg ?_ ?_⟩
  · exact add_nonneg (add_nonneg (add_nonneg (by norm_num)
      (log_nonneg (by linarith))) (log_nonneg (by linarith))) (by positivity)
  · linarith only [h.large,h.dim,hg,hx',
      log_le_sub_one_of_pos (show 0 < 2*s.D by linarith)]

lemma relative (hr : s.α ≤ r) (hR : 1 ≤ R) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hx : Major R (100*H)) (hy : Major ε⁻¹ (100*H)) :
    (2+s.D+1/r+log (2*R/ε))^s.L ≤ log s.K := by
  have hr' := s.hα.trans_le hr
  have hd := s.hd
  have hz := ((Major.two.mul hx).div hy).log_le (by positivity)
  apply h.for_cut
  · have hl := log_nonneg ((one_le_div hε).mpr (show ε ≤ 2*R by linarith))
    positivity
  · linarith only [h.large,h.dim,h.inv_rate hr,hz]

lemma cover (hR : 1 ≤ R) (hx : Major R (100*H)) : s.CoverSize R := by
  have hl := h.relative (alpha_gauge s) hR zero_lt_one le_rfl hx
    (by rw [inv_one]; exact Major.one.mono (by linarith only [h.large]))
  simpa only [Stage.CoverSize,div_one] using hl

lemma multi (hr : s.α ≤ r) (hp : (p:ℝ) ≤ H) (he : 0 < ε) (he' : ε ≤ 1)
    (hi : Major ε⁻¹ (100*H)) :
    (2+s.D+p+1/r+log (2/ε))^s.L ≤ log s.K := by
  have hr' := s.hα.trans_le hr
  have hd := s.hd
  have hz := (Major.two.div hi).log_le (by positivity)
  apply h.for_cut
  · have hl := log_nonneg ((one_le_div he).mpr (show ε ≤ 2 by linarith))
    positivity
  · linarith only [h.large,h.dim,h.inv_rate hr,hz,hp]

lemma cut_size (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ H) (hy' : y ≤ H)
    (hR : 4 ≤ R) (he : 0 < ε) (he' : ε ≤ 1)
    (hr : Major R (100*H)) (hi : Major ε⁻¹ (100*H)) : s.CutSize R ε x y := by
  have hd := s.hd
  have hξ := s.hξ
  have hz := ((Major.two.mul hr).div hi).log_le (by positivity)
  refine ⟨s.hk,hd,hR,hξ,s.hξ',he,he',h.for_cut ?_ ?_⟩
  · have hl := log_nonneg ((one_le_div he).mpr (show ε ≤ 2*R by linarith))
    positivity
  · linarith only [h.large,h.dim,h.xi,hz,hx',hy']

end Reserves

end LogRank.ScaleNumbers
