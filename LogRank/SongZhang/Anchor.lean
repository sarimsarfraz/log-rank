module
public import LogRank.SongZhang.Interpolation
public import LogRank.SongZhang.Expansion
public import LogRank.SongZhang.PredictAll

/-! The expanded tensor bound controls the interpolation metric. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]

omit [DecidableEq X] in
lemma dot_sub_le (u v : X → ℝ) : (u-v) ⬝ᵥ (u-v) ≤ 2 * (u ⬝ᵥ u) + 2 * (v ⬝ᵥ v) := by
  have h := dot_nn (u + v)
  rw [dot_sub_sq]
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm v u] at h
  linarith

namespace Points
variable (p : Points X ι)

def values (x : X) (t : ℝ) : X → ℝ := fun y => gauss p.z t y x

def shifted (x : X) (t : ℝ) : Matrix X ι ℝ :=
  diagonal (p.values x t) * Matrix.of (p.diff x)

omit [Fintype X] [DecidableEq X] in
lemma env_diff (x : X) (t : ℝ) :
    env (fun y => root p.pd.posSemidef *ᵥ p.diff x y) t = p.values x t := by
  ext y
  rw [env,← p.z_diff,values,gauss_apply,dot_sub_sq,dot_sub_sq,dotProduct_comm (p.z x) (p.z y)]
  congr 3
  ring

omit [Fintype X] [DecidableEq X] in
lemma mask_form (x : X) (t : ℝ) :
    mask (p.values x t) (box (form (p.diff x) p.W) t) = gauss p.z t := by
  have h := form_gram (p.diff x) (root p.pd.posSemidef)
  rw [root_gram] at h
  rw [h,← p.env_diff,← gauss_mask]
  ext i j
  rw [gauss_apply,gauss_apply,← p.z_diff,← p.z_diff,sub_sub_sub_cancel_left]
  rw [dot_sub_sq,dot_sub_sq,dotProduct_comm (p.z j) (p.z i),add_comm (p.z j ⬝ᵥ p.z j)]

lemma column_bound (x : X) {t : ℝ} (ht : 0 ≤ t) :
    let R := features p.z t
    (back R *ᵥ p.values x t) ⬝ᵥ (back R *ᵥ p.values x t) ≤ 1 := by
  let R := features p.z t
  have h : p.values x t = R *ᵥ R x := by
    ext i
    exact (feat_dot _ ht i x).symm
  change (back R *ᵥ _) ⬝ᵥ (back R *ᵥ _) ≤ _
  rw [h,mulVec_mulVec]
  exact (back_small R (R x)).trans_eq ((feat_dot _ ht x x).trans (gauss_self _ _ _))

lemma shifted_bound (x : X) {t : ℝ} (ht : 0 ≤ t) {F : Mat ι} (hF : F.PosDef)
    (h : Dom (form (p.diff x) F) (box (form (p.diff x) p.W) t)) :
    Small (back (features p.z t) * (p.shifted x t * root hF.posSemidef)) := by
  have he := h.mask (p.values x t)
  rw [mask_form,mask_eq,diagonal_transpose] at he
  apply (factor (B := features p.z t) (A := p.shifted x t * root hF.posSemidef) ?_).2
  rw [feat_gram _ ht,transpose_mul,root_symm,← Matrix.mul_assoc,
    Matrix.mul_assoc (p.shifted x t),root_mul,shifted,transpose_mul,diagonal_transpose]
  simpa only [form,Matrix.mul_assoc] using he

lemma split_mv (x : X) (t : ℝ) (v : ι → ℝ) :
    p.L x t *ᵥ v =
      (p.s x ⬝ᵥ v) • p.values x t - (2:ℝ) • (p.shifted x t *ᵥ v) := by
  ext i
  rw [L_mv,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,shifted,
    ← mulVec_mulVec,mulVec_diagonal]
  change _ = _ * p.values x t i - 2 * (p.values x t i * (p.diff x i ⬝ᵥ v))
  rw [values,diff,smul_dotProduct,smul_eq_mul,sub_dotProduct]
  ring

lemma comparison (x : X) {t : ℝ} (ht : 0 ≤ t) {F : Mat ι} (hF : F.PosDef)
    (h : Dom (form (p.diff x) F) (box (form (p.diff x) p.W) t)) :
    Dom ((p.J x t)ᵀ * p.J x t) ((2:ℝ) • projector (p.s x) + (8:ℝ) • F⁻¹) := by
  intro v
  let R := features p.z t
  have hc := p.column_bound x ht
  have hb := p.shifted_bound x ht hF h ((root hF.posSemidef)⁻¹ *ᵥ v)
  rw [← quad_gram,← quad_gram,inv_root_gram hF] at hb
  rw [quad_gram,← mulVec_mulVec,← mulVec_mulVec,mulVec_mulVec v,right_inv (root_pd hF),
    one_mulVec] at hb
  rw [quad_gram,quad_plus,quad_smul,quad_smul,quad_projector,J,← mulVec_mulVec,
    split_mv,mulVec_sub,mulVec_smul,mulVec_smul]
  refine (dot_sub_le _ _).trans ?_
  rw [dot_scale,dot_scale]
  have ht' := mul_le_mul_of_nonneg_left hc (sq_nonneg (p.s x ⬝ᵥ v))
  linarith only [ht',hb]

lemma interpolation_cost (x : X) {t : ℝ} (ht : 0 ≤ t) {F C : Mat ι} (hF : F.PosDef)
    (h : Dom (form (p.diff x) F) (box (form (p.diff x) p.W) t))
    (hc : C.PosSemidef) (hz : quad C (p.s x) = 0)
    {b : ℝ} (hcov : Dom C (b • F)) :
    ((p.J x t)ᵀ * p.J x t * C).trace ≤ 8 * b * Fintype.card ι := by
  have hb := hcov.pair hF.inv.posSemidef
  rw [Matrix.smul_mul,right_inv hF,trace_smul,smul_eq_mul,trace_one,trace_mul_comm] at hb
  refine ((p.comparison x ht hF h).pair hc).trans ?_
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,trace_add,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,trace_mul_comm (projector _),← quad_trace,hz]
  linarith

end Points
end LogRank.SongZhang.Gram
