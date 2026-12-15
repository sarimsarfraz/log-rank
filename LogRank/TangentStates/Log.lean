module
public import LogRank.TangentStates.Ratio

/-! Logarithmic matrix differences, including singular states. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R Z : State ι} {t : ℝ}

lemma score_entry (R Z : State ι) (i j : ι) :
    (Z.Uᵀ * ((R.logM-Z.logM) * root R.psd) * R.U) j i =
    DPI.overlap R Z j i * score R Z (i,j) * √(R.eigen i) := by
  have ha : R.logM * R.U = R.U * diagonal (fun k => log (R.eigen k)) :=
    (frame R.psd.isHermitian).op_act _
  have hb : Z.Uᵀ * Z.logM = diagonal (fun k => log (Z.eigen k)) * Z.Uᵀ :=
    (frame Z.psd.isHermitian).act_op _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,root_act,← Matrix.mul_assoc _ R.U,Matrix.sub_mul,
    ha,← Matrix.mul_assoc Z.Uᵀ _ (diagonal _),Matrix.mul_sub,
    ← Matrix.mul_assoc Z.Uᵀ R.U,← Matrix.mul_assoc Z.Uᵀ Z.logM,hb,Matrix.mul_assoc (diagonal _) Z.Uᵀ,
    Matrix.mul_diagonal,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [DPI.overlap,score]
  ring

theorem score_square (R Z : State ι) :
    (spectralLaw R Z).E (fun p => score R Z p ^ 2) =
      hs2 ((R.logM-Z.logM) * root R.psd) := by
  let B := (R.logM-Z.logM) * root R.psd
  have he : hs2 (Z.Uᵀ * B * R.U) = hs2 B := by
    rw [hs2_right R.U_right,hs2_left (by rw [transpose_transpose,Z.U_right])]
  rw [← he,Law.E,Fintype.sum_prod_type,hs2,sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [show (Z.Uᵀ * B * R.U) j i = _ from score_entry R Z i j,
    mul_pow,mul_pow,sq_sqrt (R.eigen_nonneg i)]
  simp only [spectralLaw,DPI.weight]
  ring

lemma rel_le (R Z : State ι) : R.rel Z ≤ √(hs2 ((R.logM-Z.logM) * root R.psd)) := by
  rw [← score_square,← score_mean]
  exact le_sqrt_of_sq_le (Law.sq_E_le _ _)

end LogRank.TangentStates
