module
public import LogRank.TangentStates.Mixed
public import LogRank.ScaleAlgebra.Root

/-! Inverse square roots on the support and exact tensor identities. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleAlgebra

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {A B : Mat ι}

/-- Functional calculus with the value zero at the origin. -/
def recRoot (h : A.PosSemidef) : Mat ι :=
  (frame h.isHermitian).op (fun i => (√(h.isHermitian.eigenvalues i))⁻¹)

lemma recRoot_psd (h : A.PosSemidef) : (recRoot h).PosSemidef :=
  Frame.op_psd _ fun _ => inv_nonneg.mpr (sqrt_nonneg _)

lemma recRoot_sq (h : A.PosSemidef) : recRoot h * recRoot h = pinv h := by
  rw [recRoot,Frame.op_mul,pinv]
  exact congrArg _ (funext fun i => by rw [← mul_inv,mul_self_sqrt (spectral_nn h i)])

lemma recRoot_low (h : A.PosSemidef) : Dom (recRoot h * A * recRoot h) 1 := by
  let e := frame h.isHermitian
  have hx : e.op h.isHermitian.eigenvalues = A := spectral _
  suffices Dom (recRoot h * e.op h.isHermitian.eigenvalues * recRoot h) 1 by rwa [hx] at this
  ·
      unfold recRoot
      rw [Frame.op_mul,Frame.op_mul,← e.op_one]
      apply e.op_dom
      intro i
      generalize ht : h.isHermitian.eigenvalues i = z
      have hz := spectral_nn h i
      rw [ht] at hz
      rcases hz.eq_or_lt with he|hp
      · simp [← he]
      rw [mul_assoc,← mul_assoc, mul_right_comm,← mul_inv,mul_self_sqrt hz,inv_mul_cancel₀ hp.ne']

lemma pinv_unique (ha : A.PosSemidef) (he : A*B = B*A)
    (h₁ : A * B * A = A) (h₂ : B * A * B = B) : pinv ha = B := by
  let P := pinv ha
  have hp : A*P = P*A := pinv_comm ha
  have hu : A*P = A*B := by
    calc
      _ = (A*B*A)*P := by rw [h₁]
      _ = B*(A*P*A) := by
        rw [he]
        simp only [Matrix.mul_assoc]
        rw [← hp]
      _ = _ := by rw [show A*P*A = A from pinv_right ha,he]
  calc
    _ = P*A*P := (pinv_left ha).symm
    _ = P*A*B := by rw [Matrix.mul_assoc,hu,Matrix.mul_assoc]
    _ = B := by rw [← hp,hu,he,h₂]

lemma recRoot_tensor (ha : A.PosSemidef) {C : Mat κ} (hc : C.PosSemidef) :
    recRoot (kron_psd ha hc) = recRoot ha ⊗ₖ recRoot hc := by
  apply square_unique (recRoot_psd _) (kron_psd (recRoot_psd _) (recRoot_psd _))
  rw [← mul_kronecker_mul,recRoot_sq,recRoot_sq,recRoot_sq]
  apply pinv_unique
  · rw [← mul_kronecker_mul,← mul_kronecker_mul,pinv_comm,pinv_comm hc]
  · rw [← mul_kronecker_mul,← mul_kronecker_mul,pinv_right,pinv_right]
  · rw [← mul_kronecker_mul,← mul_kronecker_mul,pinv_left,pinv_left]

end LogRank.TangentStates
