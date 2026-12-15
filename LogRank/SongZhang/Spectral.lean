module
public import LogRank.SongZhang.Algebra

/-! Real functional calculus in a fixed orthogonal frame. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

structure Frame (ι : Type) [Fintype ι] [DecidableEq ι] where
  U : Mat ι
  left : Uᵀ * U = 1
  right : U * Uᵀ = 1

namespace Frame
variable (e : Frame ι)

def op (f : ι → ℝ) := e.U * diagonal f * e.Uᵀ

lemma op_symm (f : ι → ℝ) : (e.op f)ᵀ = e.op f := by
  rw [op,transpose_mul,transpose_transpose,transpose_mul,diagonal_transpose,Matrix.mul_assoc]

lemma op_mul (f g : ι → ℝ) : e.op f * e.op g = e.op (fun i => f i * g i) := by
  simp only [op,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ e.Uᵀ,e.left,Matrix.mul_one,Matrix.mul_assoc e.U,
    diagonal_mul_diagonal]

lemma op_sub (f g : ι → ℝ) : e.op f - e.op g = e.op (fun i => f i - g i) := by
  simp only [op,← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]

lemma op_add (f g : ι → ℝ) : e.op f + e.op g = e.op (fun i => f i + g i) := by
  simp only [op,← Matrix.add_mul,← Matrix.mul_add,diagonal_add]

lemma op_scale (a : ℝ) (f : ι → ℝ) : a • e.op f = e.op (fun i => a * f i) := by
  change _ = e.U * diagonal (a • f) * e.Uᵀ
  rw [op,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]

lemma op_one : e.op (fun _ => 1) = 1 := by rw [op,diagonal_one,Matrix.mul_one,e.right]

lemma op_zero : e.op (fun _ => 0) = 0 := by simp [op]

lemma op_trace (f : ι → ℝ) : (e.op f).trace = ∑ i, f i := by
  rw [op,trace_mul_cycle,e.left,Matrix.one_mul,trace_diagonal]

lemma op_det (f : ι → ℝ) : (e.op f).det = ∏ i, f i := by
  have h := congrArg Matrix.det e.left
  rw [det_mul,det_one] at h
  rw [op,det_mul,det_mul,det_diagonal,mul_comm,← mul_assoc,h,one_mul]

lemma op_psd {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) : (e.op f).PosSemidef := by
  simpa only [op,transpose_transpose] using
    psd_compress (posSemidef_diagonal_iff.mpr hf) e.Uᵀ

lemma op_dom {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : Dom (e.op f) (e.op g) := by
  apply Dom.of_psd
  rw [op_sub]
  exact op_psd _ fun i => sub_nonneg.mpr (h i)

lemma op_act (f : ι → ℝ) : e.op f * e.U = e.U * diagonal f := by
  rw [op,Matrix.mul_assoc _ e.Uᵀ,e.left,Matrix.mul_one]

lemma act_op (f : ι → ℝ) : e.Uᵀ * e.op f = diagonal f * e.Uᵀ := by
  simp only [op,← Matrix.mul_assoc,e.left,Matrix.one_mul]

lemma op_basis (f : ι → ℝ) (i : ι) : quad (e.op f) (e.U.col i) = f i := by
  rw [← gram_entry,act_op,Matrix.mul_assoc,e.left,Matrix.mul_one,diagonal_apply_eq]

lemma op_nn {f : ι → ℝ} (h : (e.op f).PosSemidef) (i : ι) : 0 ≤ f i := by
  rw [← e.op_basis f i]
  exact quad_nonneg h _

lemma col_unit (i : ι) : e.U.col i ⬝ᵥ e.U.col i = 1 := by
  rw [← gram_dot,e.left,Matrix.one_apply_eq]

lemma op_pos {f : ι → ℝ} (h : (e.op f).PosDef) (i : ι) : 0 < f i := by
  have hu : e.U.col i ≠ 0 := fun h0 => by
    have := e.col_unit i
    rw [h0,zero_dotProduct] at this
    exact zero_ne_one this
  rw [← e.op_basis f i,quad,← star_trivial (e.U.col i)]
  simpa only [star_trivial] using h.dotProduct_mulVec_pos hu

lemma op_inverse {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    (e.op f)⁻¹ = e.op (fun i => (f i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [op_mul,← e.op_one]
  exact congrArg _ (funext fun i => mul_inv_cancel₀ (hf i).ne')

lemma op_PD {f : ι → ℝ} (hf : ∀ i, 0 < f i) : (e.op f).PosDef := by
  rw [(e.op_psd (fun i => (hf i).le)).posDef_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det,e.op_det,isUnit_iff_ne_zero]
  exact (prod_pos fun i _ => hf i).ne'

lemma trace_op (A : Mat ι) (f : ι → ℝ) :
    (A * e.op f).trace = ∑ i, f i * quad A (e.U.col i) := by
  rw [op,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc]
  simp only [trace,diag_apply,Matrix.mul_diagonal,gram_entry,mul_comm]

end Frame

def frame {A : Mat ι} (h : A.IsHermitian) : Frame ι where
  U := h.eigenvectorUnitary
  left := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  right := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self h.eigenvectorUnitary

lemma spectral {A : Mat ι} (h : A.IsHermitian) :
    (frame h).op h.eigenvalues = A := by
  rw [Frame.op,← conjTranspose_eq_transpose_of_trivial]
  exact (h.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)).symm

lemma spectral_nn {A : Mat ι} (h : A.PosSemidef) (i : ι) :
    0 ≤ h.isHermitian.eigenvalues i :=
  (frame h.isHermitian).op_nn (by rw [spectral]; exact h) i

def root {A : Mat ι} (h : A.PosSemidef) : Mat ι :=
  (frame h.isHermitian).op fun i => √(h.isHermitian.eigenvalues i)

lemma root_psd {A : Mat ι} (h : A.PosSemidef) : (root h).PosSemidef :=
  Frame.op_psd _ fun _ => sqrt_nonneg _

lemma root_symm {A : Mat ι} (h : A.PosSemidef) : (root h)ᵀ = root h :=
  symm_of_psd (root_psd h)

lemma root_mul {A : Mat ι} (h : A.PosSemidef) : root h * root h = A := by
  unfold root
  rw [Frame.op_mul]
  simpa only [Real.mul_self_sqrt (spectral_nn h _)] using spectral h.isHermitian

lemma root_pd {A : Mat ι} (h : A.PosDef) : (root h.posSemidef).PosDef :=
  Frame.op_PD _ fun i => sqrt_pos.mpr
    ((frame h.isHermitian).op_pos (by rw [spectral]; exact h) i)

lemma root_gram {A : Mat ι} (h : A.PosSemidef) : (root h)ᵀ * root h = A := by
  rw [root_symm,root_mul]

lemma psd_pair {A B : Mat ι} (h : A.PosSemidef) (k : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  rw [← root_gram k,← Matrix.mul_assoc,trace_mul_cycle,root_symm]
  simpa only [root_symm] using (psd_compress h (root k)).trace_nonneg

lemma Dom.pair {A B C : Mat ι} (h : Dom A B) (k : C.PosSemidef) :
    (A * C).trace ≤ (B * C).trace := by
  have t := (h.compress (root k)).trace_le
  rwa [trace_mul_cycle,trace_mul_cycle (root k)ᵀ,root_symm,root_mul,
    trace_mul_comm,trace_mul_comm C B] at t

end LogRank.SongZhang.Gram
