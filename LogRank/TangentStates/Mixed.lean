module
public import LogRank.TangentStates.Approximate

/-! The square-root residual in the two mixed eigenbases. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R Z : State ι} {M α : ℝ}

lemma axes_small (R : State ι) : Small R.U := by
  intro v
  rw [← quad_gram,R.U_left,quad_one]

lemma col_l2 {V : Mat ι} (h : Small V) (i : ι) : ∑ j, V i j ^ 2 ≤ 1 := by
  have hv := h.transpose (Pi.single i 1)
  simpa [dotProduct,Matrix.mulVec_single,Matrix.col,Pi.single_apply,sq] using hv

def residue (R Z : State ι) (M : ℝ) (V : Mat ι) : Mat ι := Matrix.of fun i j =>
  √(R.eigen i) * overlap R Z i j - √M * V i j * √(Z.eigen j)

lemma root_act (R : State ι) :
    root R.psd * R.U = R.U * diagonal (fun i => √(R.eigen i)) :=
  (frame R.psd.isHermitian).op_act _

lemma act_root (R : State ι) :
    R.Uᵀ * root R.psd = diagonal (fun i => √(R.eigen i)) * R.Uᵀ :=
  (frame R.psd.isHermitian).act_op _

lemma residue_eq (R Z : State ι) (M : ℝ) (T : Mat ι) :
    residue R Z M (R.Uᵀ * T * Z.U) = R.Uᵀ * (root R.psd - T * (√M • root Z.psd)) * Z.U := by
  rw [Matrix.mul_sub,Matrix.sub_mul,act_root,Matrix.mul_assoc (diagonal _),
    ← Matrix.mul_assoc R.Uᵀ T,Matrix.mul_assoc _ (√M • _),Matrix.smul_mul,root_act,
    Matrix.mul_smul,← Matrix.mul_assoc _ Z.U (diagonal _)]
  ext i j
  rw [residue,of_apply,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.smul_apply,Matrix.mul_diagonal,
    smul_eq_mul,overlap,mul_assoc]

lemma Rare.residue (h : Rare R Z M α) (hM : 1 ≤ M) :
    ∃ V : Mat ι, Small V ∧ hs2 (TangentStates.residue R Z M V) ≤ M^(-α) := by
  obtain ⟨T,ht,he⟩ := h.approximate hM
  refine ⟨_,((axes_small R).transpose.comp ht).comp (axes_small Z),?_⟩
  rw [residue_eq,hs2_right Z.U_right,hs2_left (by rw [transpose_transpose,R.U_right])]
  exact he

end LogRank.TangentStates
