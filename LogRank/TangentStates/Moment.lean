module
public import LogRank.TangentStates.Reciprocal

/-! The exponential moment of order one half as a trace product. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R Z : State ι} {M α : ℝ}

lemma recRoot_quad (R Z : State ι) (i : ι) :
    quad (recRoot Z.psd) (R.U.col i) =
      ∑ j, (overlap R Z i j)^2 * (√(Z.eigen j))⁻¹ := by
  have hp : Z.Uᵀ * R.U = (R.Uᵀ * Z.U)ᵀ := by rw [transpose_mul,transpose_transpose]
  change quad (Z.U * diagonal (fun j => (√(Z.eigen j))⁻¹) * Z.Uᵀ) (R.U.col i) = _
  rw [← gram_entry,Matrix.mul_assoc R.Uᵀ,Matrix.mul_assoc _ Z.Uᵀ,hp,
    ← Matrix.mul_assoc R.Uᵀ,← Matrix.mul_assoc R.Uᵀ,Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal,transpose_apply,overlap]
  ring

theorem moment_trace (R Z : State ι) :
    halfMoment R Z = (root R.psd * R.A * recRoot Z.psd).trace := by
  let e := frame R.psd.isHermitian
  have he : root R.psd * R.A = e.op (fun i => √(R.eigen i) * R.eigen i) := by
    calc
      _ = root R.psd * e.op R.eigen := by rw [show e.op R.eigen = R.A from R.spectral]
      _ = _ := e.op_mul _ _
  rw [he,trace_mul_comm,e.trace_op]
  refine sum_congr rfl fun i _ => ?_
  change _ = _ * quad (recRoot Z.psd) (R.U.col i)
  rw [recRoot_quad,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Real.sqrt_div (R.eigen_nonneg i)]
  ring

end LogRank.TangentStates
