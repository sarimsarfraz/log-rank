module
public import LogRank.SongZhang.Basic

/-! Finite real matrix tools for Gaussian interpolation. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma dot_nn (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simpa only [star_trivial] using dotProduct_star_self_nonneg v

lemma dot_eq_zero {v : ι → ℝ} : v ⬝ᵥ v = 0 ↔ v = 0 := by
  simpa only [star_trivial] using dotProduct_star_self_eq_zero (v := v)

lemma dot_sq (v : ι → ℝ) : v ⬝ᵥ v = ∑ i, (v i)^2 := by simp only [dotProduct,sq]

lemma dot_cs (v w : ι → ℝ) : (v ⬝ᵥ w)^2 ≤ v ⬝ᵥ v * (w ⬝ᵥ w) := by
  rw [dot_sq,dot_sq]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma dot_scale (r : ℝ) (v : ι → ℝ) : (r • v) ⬝ᵥ (r • v) = r^2 * (v ⬝ᵥ v) := by
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,sq,mul_assoc]

lemma dot_sub_sq (v w : ι → ℝ) :
    (v-w) ⬝ᵥ (v-w) = v ⬝ᵥ v + w ⬝ᵥ w - 2 * (v ⬝ᵥ w) := by
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm w v]
  ring

lemma quad_scale (A : Mat ι) (r : ℝ) (v : ι → ℝ) :
    quad A (r • v) = r^2 * quad A v := by
  simp only [quad,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,sq,mul_assoc]

lemma quad_plus (A B : Mat ι) (v : ι → ℝ) : quad (A+B) v = quad A v + quad B v := by
  simp only [quad,add_mulVec,dotProduct_add]

lemma quad_gram (A : Matrix ι κ ℝ) (v : κ → ℝ) :
    quad (Aᵀ * A) v = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  rw [quad,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

lemma mv_dot (A : Matrix ι κ ℝ) (v : ι → ℝ) (w : κ → ℝ) :
    v ⬝ᵥ (A *ᵥ w) = (Aᵀ *ᵥ v) ⬝ᵥ w := by rw [dotProduct_mulVec,mulVec_transpose]

omit [Fintype ι] [Fintype τ] in
lemma col_mul (A : Matrix ι κ ℝ) (B : Matrix κ τ ℝ) (j : τ) :
    (A * B).col j = A *ᵥ B.col j := rfl

omit [Fintype κ] [Fintype τ] in
lemma gram_dot (A : Matrix ι κ ℝ) (B : Matrix ι τ ℝ) (i : κ) (j : τ) :
    (Aᵀ * B) i j = A.col i ⬝ᵥ B.col j := rfl

omit [Fintype κ] in
lemma gram_entry (A : Matrix ι κ ℝ) (F : Mat ι) (i : κ) :
    (Aᵀ * F * A) i i = quad F (A.col i) := by
  rw [Matrix.mul_assoc,gram_dot,col_mul,quad]

lemma hs2_nn (A : Matrix ι κ ℝ) : 0 ≤ hs2 A := by unfold hs2; positivity

lemma hs2_trace (A : Matrix ι κ ℝ) : hs2 A = (A * Aᵀ).trace := by
  simp only [hs2,trace,diag_apply,Matrix.mul_apply,transpose_apply,sq]

lemma hs2_tr (A : Matrix ι κ ℝ) : hs2 A = (Aᵀ * A).trace :=
  (hs2_trace A).trans (trace_mul_comm _ _)

lemma hs2_transpose (A : Matrix ι κ ℝ) : hs2 Aᵀ = hs2 A := by
  rw [hs2_trace,transpose_transpose,← hs2_tr]

lemma hs2_cols (A : Matrix ι κ ℝ) : hs2 A = ∑ j, A.col j ⬝ᵥ A.col j := by
  rw [hs2_tr]
  rfl

lemma hs2_scale (r : ℝ) (A : Matrix ι κ ℝ) : hs2 (r • A) = r^2 * hs2 A := by
  simp only [hs2,Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

lemma hs2_cs (A B : Matrix ι κ ℝ) :
    ((Aᵀ * B).trace)^2 ≤ hs2 A * hs2 B := by
  rw [← hs2_transpose A,← hs2_transpose B]
  simpa only [Fintype.sum_prod_type,trace,diag_apply,Matrix.mul_apply,hs2,transpose_apply] using
    sum_mul_sq_le_sq_mul_sq univ (fun ij : κ × ι => A ij.2 ij.1) (fun ij => B ij.2 ij.1)

lemma hs2_left {A : Matrix ι κ ℝ} [DecidableEq κ] (h : Aᵀ * A = 1) (B : Matrix κ τ ℝ) :
    hs2 (A * B) = hs2 B := by
  rw [hs2_tr,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,h,Matrix.one_mul,← hs2_tr]

lemma hs2_right {A : Matrix ι κ ℝ} [DecidableEq ι] (h : A * Aᵀ = 1) (B : Matrix τ ι ℝ) :
    hs2 (B * A) = hs2 B := by
  rw [hs2_trace,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc A,h,Matrix.one_mul,← hs2_trace]

omit [Fintype ι] in
lemma symm_of_psd {A : Mat ι} (hA : A.PosSemidef) : Aᵀ = A := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hA.isHermitian

omit [Fintype κ] in
lemma gram_psd (A : Matrix ι κ ℝ) : (Aᵀ * A).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self A

omit [Fintype κ] in
lemma psd_compress {F : Mat ι} (h : F.PosSemidef) (A : Matrix ι κ ℝ) :
    (Aᵀ * F * A).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact h.conjTranspose_mul_mul_same A

lemma psd_of_quad {F : Mat ι} (hs : Fᵀ = F) (h : ∀ v, 0 ≤ quad F v) : F.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  exact ⟨by rwa [IsHermitian,conjTranspose_eq_transpose_of_trivial],
    by simpa only [star_trivial,quad] using h⟩

/-- Comparison in quadratic forms. -/
def Dom (A B : Mat ι) : Prop := ∀ v, quad A v ≤ quad B v

lemma Dom.of_psd {A B : Mat ι} (h : (B-A).PosSemidef) : Dom A B := by
  intro v
  rw [← sub_nonneg,← quad_sub]
  exact quad_nonneg h v

lemma Dom.psd {A B : Mat ι} (h : Dom A B) (ha : Aᵀ = A) (hb : Bᵀ = B) :
    (B-A).PosSemidef :=
  psd_of_quad (by rw [transpose_sub,hb,ha]) fun v => by rw [quad_sub]; exact sub_nonneg.mpr (h v)

lemma Dom.trans {A B C : Mat ι} (h : Dom A B) (k : Dom B C) :
    Dom A C := fun v => le_trans (h v) (k v)

lemma Dom.refl (A : Mat ι) : Dom A A := fun _ => le_rfl

lemma Dom.scale {A B : Mat ι} (h : Dom A B) {r : ℝ} (hr : 0 ≤ r) :
    Dom (r • A) (r • B) := by
  intro v
  rw [quad_smul,quad_smul]
  exact mul_le_mul_of_nonneg_left (h v) hr

lemma Dom.plus {A B C D : Mat ι} (h : Dom A B) (k : Dom C D) :
    Dom (A+C) (B+D) := by
  intro v
  rw [quad_plus,quad_plus]
  exact add_le_add (h v) (k v)

lemma Dom.compress {A B : Mat ι} (h : Dom A B) (T : Matrix ι κ ℝ) :
    Dom (Tᵀ * A * T) (Tᵀ * B * T) := by
  intro v
  rw [quad_compress,quad_compress]
  exact h _

lemma Dom.entry {A B : Mat ι} (h : Dom A B) (i : ι) : A i i ≤ B i i := by
  simpa [quad,mulVec,dotProduct_single,single_dotProduct] using h (Pi.single i 1)

lemma Dom.trace_le {A B : Mat ι} (h : Dom A B) : A.trace ≤ B.trace :=
  sum_le_sum fun i _ => h.entry i

lemma Dom.sum {α : Type} (s : Finset α) {A B : α → Mat ι} (h : ∀ j ∈ s, Dom (A j) (B j)) :
    Dom (∑ j ∈ s, A j) (∑ j ∈ s, B j) := by
  intro v
  rw [quad_sum,quad_sum]
  exact sum_le_sum fun i hi => h i hi v

end LogRank.SongZhang.Gram
