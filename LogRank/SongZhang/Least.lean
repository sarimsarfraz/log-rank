module
public import LogRank.SongZhang.Spectral

/-! Finite least squares and contraction factorizations. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def Small (A : Matrix ι κ ℝ) : Prop := ∀ v, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ v

lemma Small.comp {A : Matrix ι κ ℝ} {B : Matrix κ τ ℝ}
    (ha : Small A) (hb : Small B) : Small (A * B) := by
  intro v
  rw [← mulVec_mulVec]
  exact le_trans (ha _) (hb _)

lemma Small.transpose {A : Matrix ι κ ℝ} (ha : Small A) : Small Aᵀ := by
  intro v
  let w := Aᵀ *ᵥ v
  have h : (w ⬝ᵥ w)^2 ≤ v ⬝ᵥ v * (w ⬝ᵥ w) := by
    have t := dot_cs v (A *ᵥ w)
    rw [mv_dot] at t
    exact t.trans (mul_le_mul_of_nonneg_left (ha w) (dot_nn _))
  change w ⬝ᵥ w ≤ v ⬝ᵥ v
  by_contra! ht
  nlinarith [dot_nn v]

lemma Small.hs_left {A : Matrix ι κ ℝ} (h : Small A) (B : Matrix κ τ ℝ) :
    hs2 (A * B) ≤ hs2 B := by
  rw [hs2_cols,hs2_cols]
  exact sum_le_sum fun j _ => h (B.col j)

lemma Small.hs_right {A : Matrix ι κ ℝ} (h : Small A) (B : Matrix τ ι ℝ) :
    hs2 (B * A) ≤ hs2 B := by
  rw [← hs2_transpose,transpose_mul,← hs2_transpose B]
  exact h.transpose.hs_left _

lemma small_of_projection {P : Mat ι} (hs : Pᵀ = P) (he : P * P = P) : Small P := by
  intro v
  have h : v ⬝ᵥ (P *ᵥ v) = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
    rw [← quad_gram,hs,he,quad]
  have t := dot_nn (v - P *ᵥ v)
  rw [dot_sub_sq,h] at t
  linarith

variable [DecidableEq ι]

/-- The scalar inversion convention extends across the nullspace. -/
def pinv {A : Mat ι} (h : A.PosSemidef) :=
  (frame h.isHermitian).op fun i => (h.isHermitian.eigenvalues i)⁻¹

lemma pinv_symm {A : Mat ι} (h : A.PosSemidef) : (pinv h)ᵀ = pinv h :=
  Frame.op_symm _ _

lemma pinv_comm {A : Mat ι} (h : A.PosSemidef) : A * pinv h = pinv h * A := by
  have e := spectral h.isHermitian
  exact calc
    _ = (frame h.isHermitian).op h.isHermitian.eigenvalues * pinv h := by rw [e]
    _ = pinv h * (frame h.isHermitian).op h.isHermitian.eigenvalues := by
      rw [pinv,Frame.op_mul,Frame.op_mul]
      congr 1
      ext i
      exact mul_comm _ _
    _ = _ := by rw [e]

lemma pinv_left {A : Mat ι} (h : A.PosSemidef) : pinv h * A * pinv h = pinv h := by
  calc
    _ = pinv h * (frame h.isHermitian).op h.isHermitian.eigenvalues * pinv h := by
      rw [spectral]
    _ = _ := by
      simp only [pinv,Frame.op_mul]
      congr 1
      ext i
      generalize h.isHermitian.eigenvalues i = x
      by_cases hx : x = 0 <;> simp [hx]

lemma pinv_right {A : Mat ι} (h : A.PosSemidef) : A * pinv h * A = A := by
  calc
    _ = (frame h.isHermitian).op h.isHermitian.eigenvalues * pinv h *
        (frame h.isHermitian).op h.isHermitian.eigenvalues := by rw [spectral]
    _ = (frame h.isHermitian).op h.isHermitian.eigenvalues := by
      rw [pinv,Frame.op_mul,Frame.op_mul]
      congr 1
      ext i
      generalize h.isHermitian.eigenvalues i = x
      by_cases hx : x = 0 <;> simp [hx]
    _ = _ := spectral _

omit [DecidableEq ι] [Fintype ι] in
lemma cogram_psd (B : Matrix ι κ ℝ) : (B * Bᵀ).PosSemidef := by
  simpa only [transpose_transpose] using gram_psd Bᵀ

def back (B : Matrix ι κ ℝ) : Matrix κ ι ℝ := Bᵀ * pinv (cogram_psd B)

lemma back_symm (B : Matrix ι κ ℝ) : (back B * B)ᵀ = back B * B := by
  simp only [back,transpose_mul,transpose_transpose,pinv_symm,Matrix.mul_assoc]

lemma range_symm (B : Matrix ι κ ℝ) : (B * back B)ᵀ = B * back B := by
  rw [back,← Matrix.mul_assoc,transpose_mul,pinv_symm,symm_of_psd (cogram_psd B),pinv_comm]

lemma back_left (B : Matrix ι κ ℝ) : back B * B * back B = back B := by
  unfold back
  have h := pinv_left (cogram_psd B)
  rw [Matrix.mul_assoc,← Matrix.mul_assoc B,← Matrix.mul_assoc,Matrix.mul_assoc Bᵀ,
    Matrix.mul_assoc Bᵀ,h]

lemma back_small (B : Matrix ι κ ℝ) : Small (back B * B) :=
  small_of_projection (back_symm B) (by rw [← Matrix.mul_assoc,back_left])

lemma range_small (B : Matrix ι κ ℝ) : Small (B * back B) :=
  small_of_projection (range_symm B) (by rw [Matrix.mul_assoc,← Matrix.mul_assoc (back B),back_left])

lemma back_norm (B : Matrix ι κ ℝ) (v : ι → ℝ) :
    (back B *ᵥ v) ⬝ᵥ (back B *ᵥ v) = quad (pinv (cogram_psd B)) v := by
  rw [← quad_gram,back,transpose_mul,transpose_transpose,pinv_symm,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ B,pinv_left]

/-- A finite Riesz representation in the image of a possibly singular matrix. -/
lemma solve_bound (B : Matrix ι κ ℝ) {v : ι → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z, (z ⬝ᵥ v)^2 ≤ r * ((Bᵀ *ᵥ z) ⬝ᵥ (Bᵀ *ᵥ z))) :
    B *ᵥ (back B *ᵥ v) = v ∧ (back B *ᵥ v) ⬝ᵥ (back B *ᵥ v) ≤ r := by
  let d := pinv (cogram_psd B)
  let w := d *ᵥ v
  let y := Bᵀ *ᵥ w
  have he : y ⬝ᵥ y = w ⬝ᵥ v := by
    change (Bᵀ *ᵥ d *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ d *ᵥ v) = w ⬝ᵥ v
    rw [mulVec_mulVec]
    change (back B *ᵥ v) ⬝ᵥ (back B *ᵥ v) = w ⬝ᵥ v
    rw [back_norm,quad,dotProduct_comm]
  have h₁ : Bᵀ *ᵥ (v - B *ᵥ y) = 0 := by
    apply dot_eq_zero.mp
    rw [← quad_gram,transpose_transpose,quad,mulVec_sub]
    have he' : (B * Bᵀ) *ᵥ B *ᵥ y = (B * Bᵀ) *ᵥ v := by
      change _ *ᵥ B *ᵥ Bᵀ *ᵥ d *ᵥ v = _
      rw [mulVec_mulVec (d *ᵥ v),mulVec_mulVec v]
      unfold d
      rw [pinv_comm,mulVec_mulVec,← Matrix.mul_assoc,pinv_right]
    rw [he',sub_self,dotProduct_zero]
  have h₂ := h (v - B *ᵥ y)
  rw [h₁,zero_dotProduct,mul_zero] at h₂
  have h₃ : (v - B *ᵥ y) ⬝ᵥ (v - B *ᵥ y) = 0 := by
    rw [dotProduct_sub,mv_dot,h₁,zero_dotProduct,sub_zero]
    nlinarith
  have h₄ := h w
  change _ ≤ r * (y ⬝ᵥ y) at h₄
  rw [← he] at h₄
  have h₅ : y ⬝ᵥ y ≤ r := by
    by_contra! ht
    nlinarith
  have hy : back B *ᵥ v = y := by rw [back,← mulVec_mulVec]
  rw [hy]
  exact ⟨(sub_eq_zero.mp (dot_eq_zero.mp h₃)).symm,h₅⟩

lemma factor {A : Matrix ι τ ℝ} {B : Matrix ι κ ℝ}
    (h : Dom (A * Aᵀ) (B * Bᵀ)) : B * (back B * A) = A ∧ Small (back B * A) := by
  have ht (v : τ → ℝ) : B *ᵥ ((back B * A) *ᵥ v) = A *ᵥ v ∧
      ((back B * A) *ᵥ v) ⬝ᵥ ((back B * A) *ᵥ v) ≤ v ⬝ᵥ v := by
    rw [← mulVec_mulVec]
    apply solve_bound B (dot_nn v)
    intro z
    rw [mv_dot,mul_comm]
    refine (dot_cs _ _).trans (mul_le_mul_of_nonneg_right ?_ (dot_nn _))
    rw [← quad_gram,← quad_gram,transpose_transpose,transpose_transpose]
    exact h z
  refine ⟨?_,fun v => (ht v).2⟩
  ext i j
  have e := (ht (Pi.single j 1)).1
  rw [mulVec_mulVec,mulVec_single,mulVec_single] at e
  simpa only [MulOpposite.op_one,one_smul,col_apply] using congrFun e i

lemma back_right (B : Matrix ι κ ℝ) : B * back B * B = B := by
  rw [Matrix.mul_assoc]
  exact (factor (Dom.refl (B * Bᵀ))).1

end LogRank.SongZhang.Gram
