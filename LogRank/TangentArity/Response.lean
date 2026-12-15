module
public import LogRank.TangentArity.Deviation
public import LogRank.TangentArity.Restore

/-! Evaluation on the second input and the blocks of its Gram matrix. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleSigns
variable {I V Z : Type} [Fintype I] [Fintype V] [Fintype Z]
  {R : ℝ} {B : Matrix Z (I × V) ℝ} {H : Mat (I × V)}

def response (B : Matrix Z (I × V) ℝ) (v : V → ℝ) : Matrix Z I ℝ :=
  Matrix.of fun z i => ∑ j, B z (i,j)*v j

omit [Fintype Z] in
lemma response_apply (B : Matrix Z (I × V) ℝ) (v : V → ℝ) (w : I → ℝ) :
    response B v *ᵥ w = B *ᵥ prodVec w v := by
  ext z
  simp only [response,mulVec_apply,dotProduct,Fintype.sum_prod_type,
    Matrix.row_apply,of_apply,prodVec,Finset.sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma response_op (h : Op B R) (v : V → ℝ) (hv : vnorm v ≤ 1) :
    Op (response B v) R := by
  refine ⟨h.nn,fun w => ?_⟩
  rw [response_apply]
  apply h.eval
  rw [vnorm_prod]
  exact mul_le_of_le_one_right (vnorm_nn _) hv

def blocks (H : Mat (I × V)) (p : I × I) : Mat V :=
  H.submatrix (Prod.mk p.1) (Prod.mk p.2)

omit [Fintype I] in
lemma gram_entry_response (B : Matrix Z (I × V) ℝ) (v : V → ℝ) (i j : I) :
    ((response B v)ᵀ * response B v) i j =
      ScaleSigns.block (blocks (Bᵀ * B)) v v (i,j) := by
  simp only [response,Matrix.mul_apply,transpose_apply,of_apply,ScaleSigns.block,blocks,
    submatrix_apply,mulVec_apply,dotProduct,Matrix.row_apply,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun r _ => by ring

lemma blocks_square (h : Op H R) :
    SquareSum (blocks H) (Fintype.card I * R^2) := by
  intro v
  rw [Fintype.sum_prod_type,sum_comm,mul_assoc]
  refine le_trans (b:=∑ _j : I, R^2 * vnorm v^2) ?_
    (by rw [sum_const,card_univ,nsmul_eq_mul])
  refine sum_le_sum fun j _ => ?_
  have he (i : I) (r : V) :
      (blocks H (i,j) *ᵥ v) r = (H *ᵥ embedVec j v) (i,r) := by
    simp [blocks,mulVec_apply,dotProduct,Fintype.sum_prod_type,embedVec,mul_ite]
  have hh := h.quad (embedVec j v)
  rw [embed_sq] at hh
  simp only [vnorm_sq,dot_sq,Fintype.sum_prod_type,he] at hh ⊢
  exact hh

lemma tr_blocks_square (h : Op H R) :
    SquareSum (fun p => (blocks H p)ᵀ) (Fintype.card I * R^2) := by
  intro v
  have hh := blocks_square h.transpose v
  rw [Fintype.sum_prod_type,sum_comm]
  rw [Fintype.sum_prod_type] at hh
  exact hh

end LogRank.TangentArity.Cut
