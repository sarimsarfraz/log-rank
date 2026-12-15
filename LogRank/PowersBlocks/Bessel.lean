module
public import LogRank.PowersBlocks.Spectral

/-!
# A column bound for orthogonal rows

The normalized Gram operator is a projection even in the presence of
zero rows. Division by zero is used only on a zero row.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

lemma bessel {C : Matrix ι κ ℝ} {w : ι → ℝ} (h : C * Cᵀ = diagonal w) (k : κ) :
    (∑ i, (C i k)^2 / w i) ≤ 1 := by
  let d := diagonal (fun i => (w i)⁻¹)
  let P := Cᵀ * d * C
  have he : d * diagonal w * d = d := by
    unfold d
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => by by_cases h : w i = 0 <;> simp [h])
  have hs : Pᵀ = P := by
    simp only [P,d,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]
  have hi : P * P = P := by
    unfold P
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ C Cᵀ,h,Matrix.mul_assoc Cᵀ,
      Matrix.mul_assoc Cᵀ,he]
  have hp : P k k ≤ 1 := by
    have ho : 0 ≤ (1-P) k k := (contractive_of_projection hs hi).2.diag_nonneg
    change 0 ≤ (1 : Mat κ) k k - P k k at ho
    rw [one_apply_eq] at ho
    exact sub_nonneg.mp ho
  refine le_trans (le_of_eq ?_) hp
  unfold P d
  rw [sandwich_diag]
  exact sum_congr rfl fun i _ => div_eq_inv_mul _ _

end LogRank.PowersBlocks
