module
public import LogRank.PPTEntropy.Channel

/-! A diagonalization in any orthonormal basis gives the state entropy. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


open Real

variable [DecidableEq I]

lemma State.entropy_from_diagonal (ρ : State I) (Q : Mat I) (f : I → ℝ)
    (hq : Q * Qᴴ = 1) (hq' : Qᴴ * Q = 1) (hf : ∀ i, 0 ≤ f i)
    (hd : Qᴴ * ρ.A * Q = diagonal (fun i => (f i : ℂ))) :
    ρ.H = ∑ i, negMulLog (f i) := by
  refine le_antisymm ?_ ?_
  · simpa only [hd,diagonal_apply_eq,Complex.ofReal_re] using ρ.diag_in Q hq
  let W := ρ.basisMᴴ * Q
  have hW : W * Wᴴ = 1 := by
    rw [show W = ρ.basisMᴴ * Q from rfl,conjTranspose_mul,conjTranspose_conjTranspose,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ Q,hq,Matrix.mul_one,ρ.left]
  have hW' : Wᴴ * W = 1 := by
    rw [show W = ρ.basisMᴴ * Q from rfl,conjTranspose_mul,conjTranspose_conjTranspose,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ ρ.basisM,ρ.right,Matrix.mul_one,hq']
  have hw : W * diagonal (fun i => (f i:ℂ)) * Wᴴ =
      diagonal (fun i => (ρ.eig i:ℂ)) := by
    unfold W
    rw [← hd,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ Q,hq,Matrix.mul_one,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ Q,hq,Matrix.mul_one,ρ.basis_diag]
  have he (i : I) : ∑ j, ‖W i j‖^2 * f j = ρ.eig i := by
    rw [← diag_sandwich,hw,diagonal_apply_eq,Complex.ofReal_re]
  rw [ρ.entropy]
  calc
    _ = ∑ i, ∑ j, ‖W i j‖^2 * negMulLog (f j) := by
      rw [sum_comm (f := fun i j => ‖W i j‖^2 * negMulLog (f j))]
      simp only [← Finset.sum_mul,cols_sq hW',one_mul]
    _ ≤ _ := sum_le_sum fun i _ => (average_entropy _ f (fun _ => sq_nonneg _)
      (rows_sq hW i) hf).trans_eq (congrArg negMulLog (he i))

end LogRank.PPT
