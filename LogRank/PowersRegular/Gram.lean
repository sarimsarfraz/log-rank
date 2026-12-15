module

public import LogRank.PowersRegular.LogDet

/-!
# Integer Gram determinants and a rectangular determinant identity
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix κ ι ℝ} {η δ : ℝ}

omit [DecidableEq κ] in
lemma gram_pd (ha : LinearIndependent ℝ A.row) : (A*Aᵀ).PosDef := by
  have hp := (PosDef.one (R := ℝ) (n := ι)).mul_mul_conjTranspose_same
    (vecMul_injective_iff.mpr ha)
  rwa [Matrix.mul_one,conjTranspose_eq_transpose_of_trivial] at hp

omit [DecidableEq ι] in
lemma gram_integral (ha : ∀ x i, A x i = -1 ∨ A x i = 0 ∨ A x i = 1) :
    ∃ n : ℤ, (n:ℝ) = (A*Aᵀ).det := by
  have h (x i) : ∃ b : ℤ, (b:ℝ) = A x i := by
    rcases ha x i with h|h|h
    · exact ⟨-1,by rw [h]; norm_num⟩
    · exact ⟨0,by rw [h]; norm_num⟩
    exact ⟨1,by rw [h]; norm_num⟩
  choose b hb using h
  let B : Matrix κ ι ℤ := of b
  refine ⟨(B*Bᵀ).det,?_⟩
  rw [Int.cast_det]
  congr 1
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,transpose_apply,B,of_apply,Int.cast_sum,Int.cast_mul,hb]

lemma gram_one (ha : LinearIndependent ℝ A.row)
    (ht : ∀ x i, A x i = -1 ∨ A x i = 0 ∨ A x i = 1) : 1 ≤ (A*Aᵀ).det := by
  obtain ⟨n,hn⟩ := gram_integral ht
  have hp := (gram_pd ha).det_pos
  rw [← hn] at hp ⊢
  have hn' : 0 < n := by exact_mod_cast hp
  exact_mod_cast (show 1 ≤ n by omega)

omit [DecidableEq ι] [DecidableEq κ] in
lemma gram_trace (T : Mat ι) (A : Matrix κ ι ℝ) :
    (T * (Aᵀ*A) * Tᵀ).trace = ∑ x, ((T *ᵥ A x) ⬝ᵥ (T *ᵥ A x)) := by
  have he : A*Tᵀ = (T*Aᵀ)ᵀ := by rw [transpose_mul,transpose_transpose]
  rw [← Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm,he]
  refine sum_congr rfl fun x _ => ?_
  simp only [diag_apply,Matrix.mul_apply,transpose_apply,Matrix.mulVec,dotProduct]

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] in
lemma gram_psd (A : Matrix κ ι ℝ) : (Aᵀ*A).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self _

lemma gram_factor (A : Matrix κ ι ℝ) (hη : 0 < η) (δ : ℝ) :
    (η • (1:Mat ι) + δ • (Aᵀ*A)).det =
      η^Fintype.card ι * (1 + (δ/η) • (A*Aᵀ)).det := by
  have he : η • (1:Mat ι) + δ • (Aᵀ*A) = η • (1 + (δ/η) • (Aᵀ*A)) := by
    rw [smul_add,smul_smul,mul_div_cancel₀ _ hη.ne']
  rw [he,det_smul,← Matrix.smul_mul,det_one_add_mul_comm,Matrix.mul_smul]

/-- The volume estimate only needs a determinant with an added
multiple of the identity. Sylvester's identity reduces it to a
square Gram matrix of order equal to the number of chosen rows. -/
theorem gram_lower (ha : LinearIndependent ℝ A.row)
    (ht : ∀ x i, A x i = -1 ∨ A x i = 0 ∨ A x i = 1) (hη : 0 < η) (hδ : 0 < δ) :
    Fintype.card ι * log η + Fintype.card κ * log (δ/η) ≤
      log (η • (1:Mat ι) + δ • (Aᵀ*A)).det := by
  have hp := (gram_pd ha).smul (div_pos hδ hη)
  have hd := PosDef.one.add_posSemidef hp.posSemidef
  have hm := logdet_mono hp hd (by rw [add_sub_cancel_right]; exact PosSemidef.one)
  rw [gram_factor A hη,log_mul (by positivity) hd.det_pos.ne',log_pow]
  refine add_le_add le_rfl (le_trans ?_ hm)
  rw [det_smul,log_mul (by positivity) (gram_pd ha).det_pos.ne',log_pow]
  exact le_add_of_nonneg_right (log_nonneg (gram_one ha ht))

end LogRank.PowersRegular
