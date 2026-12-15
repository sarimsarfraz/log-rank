module
public import LogRank.ScalePrice.Data

/-! A single enlargement suffices for each normalized cut and their sum. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePrice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleTransfer ScaleCuts ScaleAssemble

variable {K D R p q ξ τ c A C α B a d κ Q : ℝ} {L Lp Lr Lt : ℕ}

lemma all_costs (hR : 4 ≤ R) (hq : 0 ≤ q) (hk : 0 < κ) (hk' : κ ≤ 1) :
    R + (R/κ)^4 ≤ κ * enlarged R κ q ∧
    R + q*(R/κ)^4 ≤ enlarged R κ q ∧ R ≤ enlarged R κ q := by
  have hr : 0 < R := by linarith
  have hx : R ≤ R/κ := (le_div_iff₀ hk).mpr (mul_le_of_le_one_right hr.le hk')
  have hp : R ≤ (R/κ)^4 :=
    hx.trans (le_self_pow₀ (by linarith) (by decide : (4:ℕ) ≠ 0))
  have hb : q+2 ≤ 2*(q+1)*R := by nlinarith only [hR,hq]
  have he : κ * enlarged R κ q = 2*(q+1)*R * (R/κ)^4 := by
    unfold enlarged
    field_simp
  have hl := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (R/κ)^4)
  rw [← he] at hl
  have hq' := mul_nonneg hq (show 0 ≤ (R/κ)^4 by positivity)
  have hpos : 0 ≤ enlarged R κ q := by unfold enlarged; positivity
  have hle := mul_le_of_le_one_left hpos hk'
  exact ⟨by linarith only [hl,hp,hq'],by linarith only [hl,hp,hr,hle],
    by linarith only [hl,hp,hr,hle,hq']⟩

namespace Data
variable (h : Data D R p q ξ τ)
include h

lemma log_target (C : ℝ) :
    log (target D R p q ξ τ C) = log τ - ξ * log (R/τ) - C * penalty D p q ξ := by
  have hr := h.rpos
  have ht := h.tpos
  rw [target,log_mul (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_rpow (by positivity),
    log_div ht.ne' hr.ne',log_div hr.ne' ht.ne',penalty]
  ring

lemma log_ratio (C : ℝ) :
    log (R / tolerance D R p q ξ τ C) =
      log (R/τ) + ξ * log (R/τ) + C * penalty D p q ξ + log 100 + log (q+1) := by
  have hq := h.qpos
  rw [log_div h.rpos.ne' (h.small_pos C).ne',tolerance,log_div (h.positive C).ne'
    (by positivity),h.log_target,log_mul (by norm_num) hq.ne',
    log_div h.rpos.ne' h.tpos.ne']
  ring

lemma enlarged_pos (C : ℝ) : 0 < enlarged R (tolerance D R p q ξ τ C) q := by
  have hr := h.rpos
  have ht := h.small_pos C
  have hq := h.qpos
  unfold enlarged
  positivity

lemma log_enlarged (hc : 10000 ≤ C) :
    log (2 * enlarged R (tolerance D R p q ξ τ C) q / (τ/2)) ≤
      12 * log (R/τ) + 6*C*penalty D p q ξ := by
  have hr := h.rpos
  have ht := h.tpos
  have hq := h.qpos
  have hx := h.small_pos C
  unfold enlarged
  rw [log_div (by positivity) (by positivity),log_div ht.ne' (by norm_num),
    log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) hq.ne',log_pow,h.log_ratio]
  push_cast
  linarith only [h.neg_log,h.log_nn,
    mul_le_of_le_one_left h.log_nn h.xle,log_le_sub_one_of_pos hq,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100),
    mul_le_mul_of_nonneg_right hc h.weight_pos.le,h.weight_ge,h.qnn]

end Data

end LogRank.ScalePrice
