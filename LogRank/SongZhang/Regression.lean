module
public import LogRank.SongZhang.Inverse
public import LogRank.SongZhang.Binary

/-! Representing an optimized quadratic penalty by a positive semidefinite matrix. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma residual_small [DecidableEq ι] (P : Matrix ι κ ℝ) :
    Small ((1 : Mat ι) - P * back P) := by
  apply small_of_projection
  · rw [transpose_sub,transpose_one,range_symm]
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    ← Matrix.mul_assoc,back_right,sub_self,sub_zero]

lemma least_bound [DecidableEq ι] (P : Matrix ι κ ℝ) (w : ι → ℝ) (x : κ → ℝ) :
    (w - P *ᵥ (back P *ᵥ w)) ⬝ᵥ (w - P *ᵥ (back P *ᵥ w)) ≤
      (w - P *ᵥ x) ⬝ᵥ (w - P *ᵥ x) := by
  have h := residual_small P (w - P *ᵥ x)
  rw [mulVec_sub,sub_mulVec,sub_mulVec,one_mulVec,one_mulVec,mulVec_mulVec x,
    back_right,sub_self,sub_zero,← mulVec_mulVec] at h
  exact h

lemma regression (P : Matrix ι κ ℝ) (T : Matrix ι τ ℝ) :
    ∃ A : Mat τ, A.PosSemidef ∧ ∀ z : τ → ℝ,
      (∀ c : κ → ℝ, quad A z ≤ (T *ᵥ z - P *ᵥ c) ⬝ᵥ (T *ᵥ z - P *ᵥ c)) ∧
      ∃ c : κ → ℝ, quad A z = (T *ᵥ z - P *ᵥ c) ⬝ᵥ (T *ᵥ z - P *ᵥ c) := by
  let R := T - P * (back P * T)
  refine ⟨Rᵀ * R,gram_psd _,fun z => ?_⟩
  rw [quad_gram]
  simp only [R,sub_mulVec,← mulVec_mulVec]
  exact ⟨least_bound P (T *ᵥ z),⟨back P *ᵥ (T *ᵥ z),rfl⟩⟩

def stack (A : Matrix ι τ ℝ) (B : Matrix κ τ ℝ) : Matrix (ι ⊕ κ) τ ℝ :=
  Matrix.of (Sum.elim A B)

lemma length_stack (A : Mat ι) (B : Mat κ) (C : Matrix κ ι ℝ)
    (v : κ → ℝ) (u : ι → ℝ) :
    let w := stack (0 : Matrix ι κ ℝ) B *ᵥ v - stack A (B * C) *ᵥ u
    w ⬝ᵥ w = quad (Aᵀ * A) u + quad (Bᵀ * B) (v - C *ᵥ u) := by
  dsimp only
  have h (i : ι) :
      (stack (0 : Matrix ι κ ℝ) B *ᵥ v) (Sum.inl i) = 0 := by
    change (0 : ι → κ → ℝ) i ⬝ᵥ v = 0
    exact zero_dotProduct _
  rw [quad_gram,quad_gram,mulVec_sub,mulVec_mulVec]
  simp only [dotProduct,Fintype.sum_sum_type,Pi.sub_apply,h,zero_sub,neg_mul_neg]
  rfl

lemma penalized (A : Mat ι) (B : Mat κ) (C : Matrix κ ι ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ F : Mat κ, F.PosSemidef ∧ ∀ z : κ → ℝ,
      (∀ c : ι → ℝ, quad F z ≤ quad A c + quad B (z - C *ᵥ c)) ∧
      ∃ c : ι → ℝ, quad F z = quad A c + quad B (z - C *ᵥ c) := by
  obtain ⟨F,hF,ho⟩ := regression (stack (root hA) (root hB * C))
    (stack (0 : Matrix ι κ ℝ) (root hB))
  simp only [length_stack,root_gram] at ho
  exact ⟨F,hF,ho⟩

end LogRank.SongZhang.Gram
