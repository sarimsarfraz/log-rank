module

public import LogRank.ScaleTransfer.Canonical

/-!
# Approximating two projections with one word of contractions

For a point far from feasibility we use one violated observation.
For a nearly feasible point we move toward the original target. A
pair of signals that agree on quadratic observations can make the
same decision. These estimates quantify progress for either move.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {G U : Type} [Fintype G] [Fintype U] {Y : Gauge G} {B : Matrix U G ℝ}
  {x z w : G → ℝ} {M a σ : ℝ}

structure StepFit (M a σ : ℝ) : Prop where
  size : 100 ≤ M
  step : 0 < a
  small : a ≤ 1
  tol : 0 < σ
  gram : a*M^2 ≤ 1
  err : 4*a*M^6 ≤ σ

lemma StepFit.pos (h : StepFit M a σ) : 0 < M := by linarith only [h.size]

lemma StepFit.unit (h : StepFit M a σ) : 1 ≤ M := by linarith only [h.size]

lemma StepFit.move (h : StepFit M a σ) {v : G → ℝ} (hv : vnorm v ≤ M^3) :
    vnorm (a • v)^2 ≤ a*σ/4 := by
  rw [vnorm_scale,abs_of_pos h.step,mul_pow]
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (vnorm_nn _) hv 2) (sq_nonneg a)
  linarith only [he,mul_le_mul_of_nonneg_left h.err h.step.le]

lemma gram_move (a : ℝ) (x w : G → ℝ) (B : Matrix U G ℝ) :
    vnorm (x - a • (Bᵀ *ᵥ (B *ᵥ x)) - w)^2 =
      vnorm (x-w)^2 + vnorm (a • (Bᵀ *ᵥ (B *ᵥ x)))^2 -
        2*a*((B *ᵥ x - B *ᵥ w) ⬝ᵥ (B *ᵥ x)) := by
  rw [sub_right_comm,vnorm_sub_sq _ (a • _),dotProduct_smul,smul_eq_mul,
    mv_dot,transpose_transpose,mulVec_sub]
  ring

lemma gram_contract (ha : 0 < a) (hm : 0 ≤ M) (hg : a*M^2 ≤ 1) (hb : Bound B M) :
    Small ((1 : Mat G) - a • (Bᵀ * B)) := by
  intro x
  rw [← vnorm_sq,← vnorm_sq,sub_mulVec,one_mulVec,smul_mulVec,← mulVec_mulVec]
  have he := gram_move a x 0 B
  simp only [sub_zero,mulVec_zero,← vnorm_sq,vnorm_scale,abs_of_pos ha,mul_pow] at he
  have hu := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (vnorm_nn _) (bound_tr hb hm (B *ᵥ x)) 2) (sq_nonneg a)
  have hi := mul_le_mul_of_nonneg_right hg (mul_nonneg ha.le (sq_nonneg (vnorm (B *ᵥ x))))
  linarith only [he,hu,hi,mul_nonneg ha.le (sq_nonneg (vnorm (B *ᵥ x)))]

lemma gram_descend (h : StepFit M a σ) (hb : Bound B M)
    (hx : vnorm x ≤ M) (hw : vnorm (B *ᵥ w) ≤ 1)
    (hf : 1+σ ≤ vnorm (B *ᵥ x)^2) :
    vnorm (x - a • (Bᵀ *ᵥ (B *ᵥ x)) - w)^2 ≤ vnorm (x-w)^2 - a*σ/2 := by
  have hh := h.pos
  have hp : vnorm (Bᵀ *ᵥ (B *ᵥ x)) ≤ M^3 :=
    (bound_tr hb hh.le _).trans ((mul_le_mul_of_nonneg_left
      ((hb x).trans (mul_le_mul_of_nonneg_left hx hh.le)) hh.le).trans_eq (by ring))
  have hu : σ ≤ 2*((B *ᵥ x - B *ᵥ w) ⬝ᵥ (B *ᵥ x)) := by
    have hi := sq_nonneg (vnorm (B *ᵥ w - B *ᵥ x))
    rw [vnorm_sub_sq] at hi
    rw [sub_dotProduct,← vnorm_sq]
    nlinarith only [hi,hf,hw,vnorm_nn (B *ᵥ w)]
  rw [gram_move a]
  linarith only [h.move hp,mul_le_mul_of_nonneg_left hu h.step.le,mul_pos h.step h.tol]

lemma near_inner (h : StepFit M a σ) (hz : vnorm z ≤ M)
    (hx : gaugeValue Y x ≤ 1+2*σ) :
    (z-project Y z) ⬝ᵥ (x-project Y z) ≤ 4*σ*M := by
  have hp : 0 < 1+2*σ := by linarith only [h.tol]
  have hw := (project_adm Y z).1
  have hi : Y.adm ((1+2*σ)⁻¹ • x) := by
    rw [adm_iff,value_scale,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact hx
  have he := project_inner z hi
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonpos,
    inv_mul_le_iff₀ hp] at he
  have hc := (le_abs_self _).trans ((dot_bound (z-project Y z) (project Y z)).trans
    ((mul_le_of_le_one_right (vnorm_nn _) hw).trans ((vnorm_sub _ _).trans
      (by linarith only [hw,hz,h.unit] : _ ≤ 2*M))))
  rw [dotProduct_sub]
  linarith only [he,mul_le_mul_of_nonneg_left hc h.tol.le]

lemma near_descend (h : StepFit M a σ) (hz : vnorm z ≤ M)
    (hx : vnorm x ≤ M) (hy : gaugeValue Y x ≤ 1+2*σ) :
    vnorm (x + a • (z-x) - project Y z)^2 ≤
      vnorm (x-project Y z)^2 - 2*a*vnorm (x-project Y z)^2 + 9*a*σ*M := by
  let w := project Y z
  have hp : vnorm (z-x) ≤ M^3 := by
    refine (vnorm_sub _ _).trans ?_
    have hi := (pow_le_pow_right₀ h.unit (by decide : 2 ≤ 3))
    nlinarith only [hi,h.size,hz,hx]
  have he : (x-w) ⬝ᵥ (z-x) = (z-w) ⬝ᵥ (x-w) - vnorm (x-w)^2 := by
    rw [dotProduct_comm,vnorm_sq,show z-x=(z-w)-(x-w) by abel,sub_dotProduct]
  change vnorm (x + a • (z-x) - w)^2 ≤ _
  rw [show x + a • (z-x) - w = (x-w) + a • (z-x) by abel,
    vnorm_add_sq,dotProduct_smul,smul_eq_mul,he]
  have hf := mul_le_mul_of_nonneg_left (near_inner h hz hy) h.step.le
  unfold w
  linarith only [h.move hp,hf,mul_le_mul_of_nonneg_left h.unit
    (mul_pos h.step h.tol).le,mul_pos h.step h.tol]

end LogRank.ScaleTransfer.Coord
