module
public import LogRank.ScaleAssemble.Point

/-! Base size, accuracy, error per slot and enlarged operator bound. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePrice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleTransfer ScaleCuts ScaleAssemble

variable {K D R p q ξ τ c A C α B a d κ Q : ℝ} {L Lp Lr Lt : ℕ}

structure Data (D R p q ξ τ : ℝ) : Prop where
  dim : 1 ≤ D
  op : 4 ≤ R
  pnn : 0 ≤ p
  qnn : 0 ≤ q
  xpos : 0 < ξ
  xle : ξ ≤ 1
  tpos : 0 < τ
  tle : τ ≤ 1

def size (D R p q ξ τ : ℝ) := 2+D+p+q+1/ξ+log (2*R/τ)
def penalty (D p q ξ : ℝ) := (D+p+q+1)/ξ
def target (D R p q ξ τ C : ℝ) :=
  τ*(τ/R)^ξ * exp (-C*(D+p+q+1)/ξ)
def tolerance (D R p q ξ τ C : ℝ) :=
  target D R p q ξ τ C / (100*(q+1))
def enlarged (R κ q : ℝ) := 2*(q+1)*(R/κ)^5

namespace Data
variable (h : Data D R p q ξ τ)
include h

lemma rpos : 0 < R := by linarith [h.op]
lemma qpos : 0 < q+1 := by linarith [h.qnn]
lemma inv : 1 ≤ 1/ξ := (one_le_div h.xpos).mpr h.xle
lemma log_nn : 0 ≤ log (R/τ) := log_nonneg ((one_le_div h.tpos).mpr (by linarith [h.op,h.tle]))

lemma neg_log : -log τ ≤ log (R/τ) := by
  rw [log_div h.rpos.ne' h.tpos.ne']
  linarith only [log_nonneg (show 1 ≤ R by linarith [h.op])]

lemma log_mono : log (R/τ) ≤ log (2*R/τ) :=
  log_le_log (div_pos h.rpos h.tpos) (div_le_div_of_nonneg_right
    (by linarith [h.rpos]) h.tpos.le)

lemma weight : D+p+q+1 ≤ penalty D p q ξ := by
  rw [penalty,le_div_iff₀ h.xpos]
  exact mul_le_of_le_one_right (by linarith [h.dim,h.pnn,h.qnn]) h.xle

lemma weight_pos : 0 < penalty D p q ξ := by linarith [h.weight,h.dim,h.pnn,h.qnn]
lemma weight_ge : q+1 ≤ penalty D p q ξ := by linarith [h.weight,h.dim,h.pnn]

lemma size_low : 4 ≤ size D R p q ξ τ := by
  unfold size
  linarith only [h.dim,h.pnn,h.qnn,h.inv,h.log_nn,h.log_mono]

lemma weight_size : penalty D p q ξ ≤ size D R p q ξ τ ^ 2 := by
  rw [penalty,← mul_one_div,sq]
  apply mul_le_mul
  · unfold size
    linarith only [h.inv,h.log_nn,h.log_mono]
  · unfold size
    linarith only [h.dim,h.qnn,h.pnn,h.log_nn,h.log_mono]
  · linarith [h.inv]
  · linarith [h.size_low]

lemma positive (C : ℝ) : 0 < target D R p q ξ τ C := by
  have := h.rpos
  have := h.tpos
  unfold target
  positivity

lemma upper (hc : 0 ≤ C) : target D R p q ξ τ C ≤ τ := by
  have hr : τ/R ≤ 1 := (div_le_one h.rpos).mpr (by linarith [h.op,h.tle])
  have ht := rpow_le_one (div_nonneg h.tpos.le h.rpos.le) hr h.xpos.le
  have hn : -C*(D+p+q+1)/ξ ≤ 0 := by
    rw [neg_mul,neg_div,mul_div_assoc]
    exact neg_nonpos.mpr (mul_nonneg hc h.weight_pos.le)
  have := h.tpos
  have := h.rpos
  exact (mul_le_of_le_one_right (by positivity : 0 ≤ τ*(τ/R)^ξ)
    (exp_le_one_iff.mpr hn)).trans (mul_le_of_le_one_right h.tpos.le ht)

lemma small_pos (C : ℝ) : 0 < tolerance D R p q ξ τ C :=
  div_pos (h.positive _) (mul_pos (by norm_num) h.qpos)

lemma small_le (hc : 0 ≤ C) : tolerance D R p q ξ τ C ≤ 1 :=
  (div_le_one (mul_pos (by norm_num) h.qpos)).mpr
    (by linarith only [h.upper hc,h.tle,h.qnn])

lemma small_loss (C : ℝ) :
    q * (19 * tolerance D R p q ξ τ C) ≤ target D R p q ξ τ C := by
  have he := div_mul_cancel₀ (target D R p q ξ τ C)
    (mul_pos (by norm_num : (0:ℝ) < 100) h.qpos).ne'
  change tolerance D R p q ξ τ C * (100*(q+1)) = _ at he
  nlinarith only [he,h.small_pos C,mul_nonneg h.qnn (h.small_pos C).le]

lemma small_first (hc : 0 ≤ C) :
    q * (2 * tolerance D R p q ξ τ C) ≤ τ/4 := by
  linarith only [h.small_loss C,h.upper hc,h.tpos]

end Data

end LogRank.ScalePrice
