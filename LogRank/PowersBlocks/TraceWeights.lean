module
public import LogRank.PowersBlocks.Compression
public import LogRank.PowersBlocks.Bessel

/-! The overlap probabilities for a projective pinching. Only
the first measurement is counted in the entropy loss. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

namespace Compression

variable (ρ : State ι) (Q : Measurement α ι)

def root := ρ.U * diagonal (fun i => √(ρ.eigen i))

lemma root_outer : root ρ * (root ρ)ᵀ = ρ.A := by
  unfold root
  rw [transpose_mul,diagonal_transpose,← Matrix.mul_assoc,Matrix.mul_assoc ρ.U,
    diagonal_mul_diagonal]
  simp only [← sq,sq_sqrt (ρ.eigen_nonneg _),ρ.spectral]

lemma root_inner : (root ρ)ᵀ * root ρ = diagonal ρ.eigen := by
  unfold root
  rw [transpose_mul,diagonal_transpose,← Matrix.mul_assoc,Matrix.mul_assoc _ ρ.Uᵀ,
    ρ.U_left,Matrix.mul_one,diagonal_mul_diagonal]
  simp only [← sq,sq_sqrt (ρ.eigen_nonneg _)]

def coeff (j : α) := (spec ρ Q j).Uᵀ * Q.F j * root ρ

lemma outer (j : α) :
    coeff ρ Q j * (coeff ρ Q j)ᵀ = diagonal (spec ρ Q j).v := by
  rw [coeff,transpose_mul,transpose_mul,transpose_transpose,Q.symm,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (root ρ),root_outer]
  have he := (spec ρ Q j).change (spec ρ Q j).v
  rw [← Spectrum.mat,spec_mat,block] at he
  simpa only [Matrix.mul_assoc] using he

lemma inner (j : α) :
    (coeff ρ Q j)ᵀ * coeff ρ Q j = (root ρ)ᵀ * Q.F j * root ρ := by
  simp only [coeff,transpose_mul,transpose_transpose,Q.symm,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (spec ρ Q j).U,Spectrum.right,Matrix.mul_one,
    Matrix.mul_assoc _ (Q.F j) (Q.F j),Q.idem]

def wt (z : α × ι) (i : ι) := (coeff ρ Q z.1 z.2 i)^2

lemma row (z : α × ι) : ∑ i, wt ρ Q z i = law ρ Q z := by
  obtain ⟨j,k⟩ := z
  have he := congrArg (fun M : Mat ι => M k k) (outer ρ Q j)
  simp only [Matrix.mul_apply,transpose_apply,diagonal_apply_eq,← sq] at he
  exact he

lemma column (i : ι) : ∑ z, wt ρ Q z i = ρ.eigen i := by
  have hi (j) : ∑ t, wt ρ Q (j,t) i = ((root ρ)ᵀ * Q.F j * root ρ) i i := by
    rw [← inner,Matrix.mul_apply]
    exact sum_congr rfl fun t _ => by rw [transpose_apply]; exact sq _
  rw [Fintype.sum_prod_type]
  simp_rw [hi]
  rw [← Matrix.sum_apply,← Matrix.sum_mul,← Matrix.mul_sum,Q.total,Matrix.mul_one,
    root_inner,diagonal_apply_eq]

lemma column_div (i : ι) : ∑ z, wt ρ Q z i / law ρ Q z ≤ (Fintype.card α:ℝ) := by
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum (s := univ) (g := fun _ : α => (1:ℝ))
    (fun j _ => bessel (outer ρ Q j) i)).trans_eq ?_
  simp

end Compression
end LogRank.PowersBlocks
