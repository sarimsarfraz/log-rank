module
public import LogRank.ScaleStep.Witness

/-! Likelihood gaps for the residual field, with a gap independent of the dimension rate. -/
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

lemma main_reg : b.s.RegSize (b.rate-4*b.gap) (b.rate-3*b.gap) 1 := by
  have hg : 1/((b.rate-3*b.gap)-(b.rate-4*b.gap)) ≤ H := by
    rw [show b.rate-3*b.gap-(b.rate-4*b.gap) = b.gap by ring]
    exact h.gap_inv
  exact h.reserves.reg (by linarith only [h.rate,h.gap_le])
    (by linarith only [h.gap]) (by linarith only [h.gap,h.rate_le]) hg zero_le_one
    (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2+1),h.reserves.large])

lemma fresh : b.s.RegSize finalRate (base/64) (10*(b.m+1:ℝ)) := by
  have ha : b.s.α ≤ base/64-finalRate := by
    have hh := alpha_final b.s
    unfold finalRate at *
    linarith only [hh,b.s.hα]
  apply h.reserves.reg (by norm_num [base,finalRate]) (by norm_num [base,finalRate])
    (by norm_num [base]) (h.reserves.inv_rate ha) (by positivity)
  linarith only [log_le_sub_one_of_pos (by positivity : 0 < 2+10*(b.m+1:ℝ)),h.mh,h.reserves.large]

lemma gap_log : 192/b.gap ≤ log b.s.K := by
  rw [div_le_iff₀ h.gap]
  linarith only [h.gap_cost,h.reserves.large]

lemma spare : exp F^4 * b.s.K^base ≤ b.s.K^(b.rate-4*b.gap) := by
  have hg : b.s.α ≤ b.rate-4*b.gap-base := by
    linarith only [alpha_rate b.s,b.s.hα,h.low_rate,h.gap]
  refine (((Major.exp_self F).pow 4).mul (Major.scale b.s.hk0 base)).le_pow b.s.hk0 ?_
  push_cast
  linarith only [h.reserves.enough hg,h.fh,h.reserves.large]

lemma shift : b.s.K^(-b.gap/3) ≤ discard G F := by
  rw [rpow_def_of_pos b.s.hk0]
  apply exp_le_exp.mpr
  linarith only [h.gap_cost,h.fh,h.gh,h.reserves.large]

lemma center : 4*b.s.K^(-finalRate/6) ≤ discard G F := by
  have ht : 6*b.s.α ≤ finalRate := by linarith only [alpha_final b.s,b.s.hα]
  have hv := field_loss h.reserves ht
  exact (hv.mono (show -100000*H ≤ -10*G-4*F by
    linarith only [h.fh,h.gh,h.reserves.large])).le

lemma event_cost :
    log (exp F/retained G)+b.s.K^(base/64) ≤ b.s.K^(base/32) := by
  apply h.reserves.restrict
  rw [retained,log_div (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp]
  linarith only [h.gh,h.fh,h.reserves.large]

end Frame

end LogRank.ScaleStep
