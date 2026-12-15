module
public import LogRank.ScaleNumbers.Lists

/-! Comparison of the two multiplier rates and cancellation of the high dimension. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNumbers
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts

variable {K D B U V L P S R W M C ξ θ δ ε N r t z d e c b a u v x y : ℝ} {p q m n : ℕ}
variable {s : Stage} {H : ℝ}

def logGain (s : Stage) := s.C*(s.D+1)/s.a

lemma logGain_nonneg (s : Stage) : 0 ≤ logGain s := by
  have := s.ha0
  have := s.hd
  have := s.hc
  unfold logGain
  positivity

lemma final_gain (s : Stage) :
    Major (multiplier s.C s.D finalRate) (3*logGain s) := by
  have hh : s.a ≤ 3*finalRate := by
    unfold finalRate
    linarith only [s.ha1,s.ha0]
  have hx : 0 < finalRate := by norm_num [finalRate,base]
  have hd : 0 ≤ s.C*(s.D+1) :=
    mul_nonneg (by linarith only [s.hc]) (by linarith only [s.hd])
  apply (Major.exp_self _).mono
  rw [logGain,← mul_div_assoc,div_le_div_iff₀ hx s.ha0]
  linarith only [mul_le_mul_of_nonneg_left hh hd]

namespace Reserves
variable (h : Reserves s H)
include h

lemma variance (ht : 0 < t) (he : 0 ≤ e) (hd : e*t⁻¹ ≤ s.T^2) :
    Major ((4*s.K^(-finalRate/6))^2*t⁻¹*e) (-100000*H) := by
  rw [mul_assoc,mul_comm t⁻¹]
  have hm := ((Major.scale s.hk0 s.α).pow 2).smaller (mul_nonneg he (by positivity)) hd
  refine (((scale_loss s finalRate).pow 2).mul hm).mono ?_
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (alpha_final s) (log_nonneg s.hk'),
    h.extra,h.large]

lemma small_pair (ht : 0 < t) (he : 0 ≤ e) (hd : e*t⁻¹ ≤ s.T^2)
    (hR : Major R H) (hd' : 0 < δ) (hi : Major δ⁻¹ H)
    (hε : 0 ≤ ε) (hε' : ε ≤ δ/2) :
    (multiplier s.C s.D finalRate)^2 *
      ((4*s.K^(-finalRate/6))^2*t⁻¹*(e*R^2)) + ε^2 ≤ δ^2 := by
  let F := multiplier s.C s.D finalRate
  let Y := (4*s.K^(-finalRate/6))^2*t⁻¹*e
  have hy : Major Y (-100000*H) := h.variance ht he hd
  have hv : Major F (3*H) := (final_gain s).mono
    (by unfold logGain; linarith only [h.logM])
  have hd₂ : Major (δ^2)⁻¹ ((2:ℕ)*H) := by rw [← inv_pow]; exact hi.pow 2
  have hh : 2 * (F^2 * (Y * R^2)) ≤ δ^2 := by
    refine (Major.two.mul ((hv.pow 2).mul (hy.mul (hR.pow 2)))).le_of_inv hd₂
      (by positivity) ?_
    push_cast
    linarith only [h.large]
  rw [← mul_assoc _ e (R^2)]
  change F^2*(Y*R^2)+ε^2 ≤ δ^2
  nlinarith only [hh,hε,hε',sq_nonneg δ]

end Reserves

end LogRank.ScaleNumbers
