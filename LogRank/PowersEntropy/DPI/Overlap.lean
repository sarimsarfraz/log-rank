module
public import LogRank.PowersEntropy.Resolution

/-! Relative entropy written using two eigenbases and their overlaps. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {ι κ : Type} [Fintype ι]

lemma quad_col (F : Mat ι) (T : Matrix ι κ ℝ) (j : κ) :
    quad F (T.col j) = (Tᵀ * F * T) j j := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,quad,dotProduct]
  exact sum_congr rfl fun i _ => rfl

lemma sandwich_diag [DecidableEq ι] (T : Matrix ι κ ℝ) (d : ι → ℝ) (j : κ) :
    (Tᵀ * diagonal d * T) j j = ∑ i, d i * (T i j)^2 := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal,transpose_apply]
  ring

namespace State
variable [DecidableEq ι] (ρ σ : State ι)

lemma quad_eigen (j : ι) : quad ρ.A (ρ.U.col j) = ρ.eigen j := by
  rw [quad_col,← ρ.spectral,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ρ.U_left,one_mul,Matrix.mul_assoc,ρ.U_left,Matrix.mul_one,diagonal_apply_eq]

lemma quad_spectral {κ : Type} (T : Matrix ι κ ℝ) (j : κ) :
    quad ρ.A (T.col j) = ∑ i, ρ.eigen i * ((ρ.Uᵀ * T) i j)^2 := by
  rw [quad_col,← ρ.spectral,← sandwich_diag,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc]

end State

namespace DPI

variable [DecidableEq ι] (ρ σ : State ι)

/-- Overlap from an input eigenbasis to the reference eigenbasis. -/
def overlap : Mat ι := σ.Uᵀ * ρ.U

def weight (i j : ι) : ℝ := ρ.eigen i * (overlap ρ σ j i)^2

lemma weight_nn (i j : ι) : 0 ≤ weight ρ σ i j :=
  mul_nonneg (ρ.eigen_nonneg i) (sq_nonneg _)

lemma overlap_left : (overlap ρ σ)ᵀ * overlap ρ σ = 1 := by
  rw [overlap,transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc σ.U,
    σ.U_right,one_mul,ρ.U_left]

lemma overlap_norm (i : ι) : ∑ j, (overlap ρ σ j i)^2 = 1 := by
  have h := congrArg (fun M : Mat ι => M i i) (overlap_left ρ σ)
  simpa only [Matrix.mul_apply,transpose_apply,← sq,Matrix.one_apply_eq] using h

lemma weight_row (i : ι) : ∑ j, weight ρ σ i j = ρ.eigen i := by
  rw [show (∑ j, weight ρ σ i j) = ρ.eigen i * ∑ j, (overlap ρ σ j i)^2 from
    (Finset.mul_sum _ _ _).symm,overlap_norm,mul_one]

lemma weight_sum : ∑ i, ∑ j, weight ρ σ i j = 1 := by
  simp only [weight_row,ρ.eigen_sum]

lemma quad_overlap (j : ι) : quad ρ.A (σ.U.col j) = ∑ i, weight ρ σ i j := by
  rw [ρ.quad_spectral]
  refine sum_congr rfl fun i _ => ?_
  rw [weight,overlap,← transpose_apply (σ.Uᵀ * ρ.U) i j,transpose_mul,transpose_transpose]

variable {ρ σ}

lemma weight_eq_zero (h : ρ.AC σ) (i j : ι) (hb : σ.eigen j = 0) :
    weight ρ σ i j = 0 := by
  have he := h _ ((σ.quad_eigen j).trans hb)
  rw [quad_overlap] at he
  exact (sum_eq_zero_iff_of_nonneg (fun i _ => weight_nn ρ σ i j)).mp he i (mem_univ _)

lemma weight_pos (h : ρ.AC σ) {i j : ι} (hw : weight ρ σ i j ≠ 0) :
    0 < ρ.eigen i ∧ 0 < σ.eigen j := by
  refine ⟨lt_of_le_of_ne (ρ.eigen_nonneg i) (fun he => hw ?_),
    lt_of_le_of_ne (σ.eigen_nonneg j) (fun he => hw (weight_eq_zero h i j he.symm))⟩
  rw [weight,← he,zero_mul]

variable (ρ σ)

lemma weighted_left (f : ι → ℝ) : ∑ i, ∑ j, weight ρ σ i j * f i =
    ∑ i, ρ.eigen i * f i := by
  simp only [← Finset.sum_mul,weight_row]

lemma weighted_right (f : ι → ℝ) : ∑ i, ∑ j, weight ρ σ i j * f j =
    (ρ.A * (σ.U * diagonal f * σ.Uᵀ)).trace := by
  rw [Finset.sum_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc]
  simp only [Matrix.trace,diag_apply,Matrix.mul_diagonal,← quad_col,quad_overlap,
    Finset.sum_mul]

lemma weighted_log_left :
    ∑ i, ∑ j, weight ρ σ i j * log (ρ.eigen i) = -ρ.H := by
  rw [weighted_left,State.H,neg_neg]

lemma weighted_log_right :
    ∑ i, ∑ j, weight ρ σ i j * log (σ.eigen j) = (ρ.A * σ.logM).trace :=
  weighted_right ρ σ (fun j => log (σ.eigen j))

end DPI
end LogRank.PowersEntropy
