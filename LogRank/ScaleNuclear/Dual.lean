module
public import LogRank.CubeJets.Polar

/-! Rectangular trace-norm duality with a maximizing contraction. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNuclear
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {I J L N : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype N]

lemma ip_flip (A B : Matrix I J ℝ) : ip A B = (A * Bᵀ).trace := by
  rw [ip_comm,ip,trace_mul_comm]

lemma dual (A : Matrix I J ℝ) {B : Matrix I J ℝ} (hb : Small B) :
    |ip A B| ≤ nuclear A := by
  let R := root (cogram_psd A)
  have h : R * Rᵀ = A * Aᵀ := by rw [show Rᵀ = R from root_symm _,root_mul]
  obtain ⟨he,hs⟩ := factor (show Dom (A * Aᵀ) (R * Rᵀ) by rw [h]; exact Dom.refl _)
  have hh := psd_contract (root_psd (cogram_psd A)) (hs.comp hb.transpose)
  rw [← Matrix.mul_assoc,he] at hh
  rw [ip_flip]
  exact hh

theorem polar (A : Matrix I J ℝ) : ∃ B : Matrix I J ℝ, Small B ∧ ip A B = nuclear A := by
  let R := root (cogram_psd A)
  have h : R * Rᵀ = A * Aᵀ := by rw [show Rᵀ = R from root_symm _,root_mul]
  obtain ⟨he,hs⟩ := factor (show Dom (R * Rᵀ) (A * Aᵀ) by rw [h]; exact Dom.refl _)
  exact ⟨_,hs.transpose,by rw [ip_flip,transpose_transpose,he]; rfl⟩

lemma right_adjoint (M : Matrix I J ℝ) (B : Matrix J L ℝ) (T : Matrix I L ℝ) :
    ip (M * B) T = ip M (T * Bᵀ) := by
  rw [ip,ip,transpose_mul,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]

lemma contract_left {A : Matrix I J ℝ} (M : Matrix J L ℝ) (ha : Small A) :
    nuclear (A*M) ≤ nuclear M := by
  obtain ⟨T,ht,he⟩ := polar (A*M)
  rw [← he,ip_adjoint]
  exact (le_abs_self _).trans (dual M (ha.transpose.comp ht))

lemma contract_right {B : Matrix L N ℝ} (M : Matrix J L ℝ) (hb : Small B) :
    nuclear (M*B) ≤ nuclear M := by
  obtain ⟨T,ht,he⟩ := polar (M*B)
  rw [← he,right_adjoint]
  exact (le_abs_self _).trans (dual M (ht.comp hb.transpose))

theorem contract {A : Matrix I J ℝ} {B : Matrix L N ℝ} (M : Matrix J L ℝ)
    (ha : Small A) (hb : Small B) : nuclear (A * M * B) ≤ nuclear M :=
  (contract_right _ hb).trans (contract_left _ ha)

lemma nonneg (A : Matrix I J ℝ) : 0 ≤ nuclear A :=
  (root_psd (cogram_psd A)).trace_nonneg

lemma triangle (A B : Matrix I J ℝ) : nuclear (A+B) ≤ nuclear A + nuclear B := by
  obtain ⟨T,ht,he⟩ := polar (A+B)
  rw [← he,ip_add]
  exact add_le_add ((le_abs_self _).trans (dual A ht)) ((le_abs_self _).trans (dual B ht))

lemma transpose_le (A : Matrix I J ℝ) : nuclear Aᵀ ≤ nuclear A := by
  obtain ⟨T,ht,he⟩ := polar Aᵀ
  have h := dual A ht.transpose
  rw [ip_flip,transpose_transpose] at h
  rw [← he,ip,transpose_transpose]
  exact (le_abs_self _).trans h

@[simp] lemma transpose_eq (A : Matrix I J ℝ) : nuclear Aᵀ = nuclear A :=
  (transpose_le A).antisymm (by simpa only [transpose_transpose] using transpose_le Aᵀ)

end LogRank.ScaleNuclear
