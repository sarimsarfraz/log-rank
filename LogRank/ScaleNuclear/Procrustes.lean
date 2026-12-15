module
public import LogRank.ScaleNuclear.Basic

/-! Symmetric residual estimates using a single rectangular polar contraction. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNuclear
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {I J L N : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype N]

lemma hs2_sub (A B : Matrix I J ℝ) :
    hs2 (A-B) = hs2 A + hs2 B - 2 * ip A B := by
  rw [← ip_self,ip_sub,ip_sub_right,ip_sub_right,ip_self,ip_self,ip_comm B A]
  ring

lemma align_bound {A : Matrix I L ℝ} {B : Matrix J L ℝ} {T : Matrix I J ℝ}
    (ht : Small T) (he : ip (A*Bᵀ) T = nuclear (A*Bᵀ)) :
    hs2 (A-T*B) ≤ hs2 A + hs2 B - 2 * nuclear (A*Bᵀ) := by
  rw [← he,right_adjoint,transpose_transpose,hs2_sub]
  gcongr
  exact ht.hs_left B

/-- The two residual terms cancel exactly, without extending a partial isometry. -/
theorem procrustes (A : Matrix I L ℝ) (B : Matrix J L ℝ) {η : ℝ}
    (hη : 0 ≤ η) (h : hs2 A + hs2 B - 2 * nuclear (A * Bᵀ) ≤ η^2) :
    nuclear (Aᵀ * A - Bᵀ * B) ≤ (2 * fnorm B + η) * η := by
  obtain ⟨T,ht,he⟩ := polar (A * Bᵀ)
  have h₁ := (fnorm_iff hη).mpr ((align_bound ht he).trans h)
  have h₂ : fnorm (B-Tᵀ*A) ≤ η := by
    have h' : ip (B*Aᵀ) Tᵀ = nuclear (B*Aᵀ) := by
      rw [flip,← he,ip_flip,ip,transpose_mul,transpose_transpose,transpose_transpose]
    apply (fnorm_iff hη).mpr
    apply (align_bound ht.transpose h').trans
    rwa [add_comm,flip]
  have h₃ : fnorm A ≤ fnorm B + η := by
    have g := fnorm_add (A-T*B) (T*B)
    rw [sub_add_cancel] at g
    rw [add_comm]
    exact g.trans (add_le_add h₁ (fnorm_small_left ht B))
  have h₄ : Aᵀ * A - Bᵀ * B =
      Aᵀ * (A-T*B) - (B-Tᵀ*A)ᵀ * B := by
    rw [Matrix.mul_sub,transpose_sub,transpose_mul,transpose_transpose,
      Matrix.sub_mul,Matrix.mul_assoc]
    abel
  rw [h₄]
  apply (sub_le _ _).trans
  apply (add_le_add (schatten' _ _) (schatten' _ _)).trans
  rw [fnorm_tr,fnorm_tr]
  calc
    _ ≤ (fnorm B + η) * η + η * fnorm B := add_le_add
      (mul_le_mul h₃ h₁ (fnorm_nn _) (add_nonneg (fnorm_nn _) hη))
      (mul_le_mul_of_nonneg_right h₂ (fnorm_nn _))
    _ = _ := by ring

lemma tangent (A : Matrix I L ℝ) (B : Matrix J L ℝ) :
    2 * nuclear (A * Bᵀ) ≤ hs2 A + hs2 B := by
  nlinarith only [sq_nonneg (fnorm A - fnorm B),fnorm_sq A,fnorm_sq B,schatten A B]

end LogRank.ScaleNuclear
