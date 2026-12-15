module
public import LogRank.ScalePrice.Enlarge

/-! The accuracy after transfer beats six times the requested witness threshold. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePrice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleTransfer ScaleCuts ScaleAssemble

variable {K D R p q ξ τ c A C α B a d κ Q : ℝ} {L Lp Lr Lt : ℕ}

def sufficient (A : ℝ) := 10000*(1+A/base)

lemma sufficient_nonneg (ha : 0 ≤ A) (hc : sufficient A ≤ C) : 10000 ≤ C := by
  unfold sufficient at hc
  linarith only [hc,div_nonneg ha (show 0 ≤ base by norm_num [base])]

lemma log_transfer (ht : 0 < τ) (hq : 0 < Q) (A D ξ : ℝ) :
    log (τ/2 * ((τ/2)/Q)^(ξ/1000) * exp (-A*(D+1)*(1+1/(ξ/1000))/base)) =
    log τ - log 2 - (ξ/1000)*log (2*Q/τ) - A/base*((D+1)*(1+1/(ξ/1000))) := by
  rw [log_mul (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_rpow (by positivity),
    log_div (by positivity) ht.ne',log_mul (by norm_num) hq.ne',
    log_div (by positivity) hq.ne',log_div ht.ne' (by norm_num)]
  ring

namespace Data
variable (h : Data D R p q ξ τ)
include h

lemma entropy_loss :
    (D+1)*(1+1/(ξ/1000)) ≤ 1001 * penalty D p q ξ := by
  have hi : 1/(ξ/1000) = 1000/ξ := by ring
  rw [hi]
  have hg : (D+1)*(1000/ξ) ≤ 1000 * penalty D p q ξ := by
    unfold penalty
    rw [← mul_div_assoc,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ h.xpos.le
    linarith only [h.pnn,h.qnn]
  linarith only [hg,h.weight,h.pnn,h.qnn]

lemma accuracy_loss (ha : 0 ≤ A) (hc : sufficient A ≤ C) (hq : 0 < Q)
    (hl : log (2*Q/(τ/2)) ≤ 12*log (R/τ) + 6*C*penalty D p q ξ) :
    6*target D R p q ξ τ C ≤
      τ/2*((τ/2)/Q)^(ξ/1000) * exp (-A*(D+1)*(1+1/(ξ/1000))/base) := by
  have ht := h.tpos
  have hx := h.xpos
  have hp := h.weight_pos
  have hz := h.positive C
  have h₀ := sufficient_nonneg ha hc
  have hb : 0 < base := by norm_num [base]
  have hq' : log (2*Q/τ) ≤ log (2*Q/(τ/2)) :=
    log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith only [ht]))
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) hz.ne',h.log_target,log_transfer ht hq]
  have h₁ := mul_le_mul_of_nonneg_left (hq'.trans hl) hx.le
  have h₂ := mul_le_mul_of_nonneg_left h.entropy_loss (div_nonneg ha hb.le)
  have h₃ := mul_le_mul_of_nonneg_right hc hp.le
  have h₄ := mul_le_of_le_one_left (mul_nonneg (show 0 ≤ C by linarith only [h₀]) hp.le) h.xle
  unfold sufficient at h₃
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),h₁,h₂,h₃,h₄,
    mul_nonneg hx.le h.log_nn,h.weight_ge,h.qnn,mul_le_mul_of_nonneg_right h₀ hp.le]

lemma accuracy (ha : 0 ≤ A) (hc : sufficient A ≤ C) :
    let Q := enlarged R (tolerance D R p q ξ τ C) q
    6*target D R p q ξ τ C ≤
      τ/2*((τ/2)/Q)^(ξ/1000) * exp (-A*(D+1)*(1+1/(ξ/1000))/base) :=
  h.accuracy_loss ha hc (h.enlarged_pos C) (h.log_enlarged (sufficient_nonneg ha hc))

end Data

end LogRank.ScalePrice
