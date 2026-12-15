module
public import LogRank.TangentArity.GramError

/-! The Frobenius error seen by a contracted output. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {W I V X Y : Type} [Fintype W] [Fintype I] [Fintype V] [Fintype X] [Fintype Y]
  {μ : Law X} {d : ℝ} {y : Y → ℝ}

def contractY (W : Type) [DecidableEq W] (y : Y → ℝ) : Matrix W (W × Y) ℝ :=
  Matrix.of fun w wy => if wy.1 = w then y wy.2 else 0

variable [DecidableEq W]

omit [Fintype Y] in
lemma transpose_contract (y : Y → ℝ) (w : W → ℝ) :
    (contractY W y)ᵀ *ᵥ w = prodVec w y := by
  ext i
  simp [contractY,mulVec_apply,dotProduct,prodVec,mul_comm]

lemma contract_op (W : Type) [Fintype W] [DecidableEq W] (h : vnorm y ≤ 1) :
    Op (contractY W y) 1 := by
  rw [← transpose_transpose (contractY W y)]
  apply Op.transpose
  refine ⟨zero_le_one,fun w => ?_⟩
  rw [transpose_contract,vnorm_prod,one_mul]
  exact mul_le_of_le_one_right (vnorm_nn _) h

variable (T : Matrix ((I × W) × Y) V ℝ) (v : V → ℝ)

omit [Fintype W] [Fintype I] [Fintype Y] [DecidableEq W] in
lemma response_restore (d : ℝ) (w : W) (j : Y) (i : I) :
    response (restore d T) v (w,j) i = √d * (T *ᵥ v) ((i,w),j) := by
  simp only [response,restore,unfoldMark,mulVec_apply,of_apply,Matrix.smul_apply,
    smul_eq_mul,dotProduct,Matrix.row_apply,Finset.mul_sum,mul_assoc]

omit [DecidableEq W] in
lemma restore_norm (hd : 0 ≤ d) :
    hs2 (response (restore d T) v) = d * vnorm (T *ᵥ v)^2 := by
  simp only [hs2,vnorm_sq,dot_sq,Fintype.sum_prod_type,response_restore,mul_pow,sq_sqrt hd,
    Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

omit [DecidableEq W] in
lemma restore_cost (hd : 0 ≤ d) (a : Signal μ V) :
    (baseline a (restore d T)).trace = d * μ.E (fun x => vnorm (T *ᵥ a.v x)^2) := by
  simp only [baseline_trace,restore_norm _ _ hd,Law.E_mul_left]

omit [Fintype I] in
lemma contract_entry (d : ℝ) (y : Y → ℝ) (w : W) (i : I) :
    (contractY W y * response (restore d T) v) w i =
      √d * (block T v *ᵥ y) (i,w) := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,contractY,of_apply,ite_mul,
    zero_mul,response_restore]
  simp only [← ite_sum_zero, sum_ite_eq',mem_univ,ite_true]
  rw [mulVec_apply (block T v) y,dotProduct,mul_sum]
  simp only [Matrix.row_apply,block,asMat,of_apply]
  exact sum_congr rfl fun _ _ => by ring

lemma contract_norm (hd : 0 ≤ d) (y : Y → ℝ) :
    hs2 (contractY W y * response (restore d T) v) =
      d * vnorm (block T v *ᵥ y)^2 := by
  simp only [hs2,vnorm_sq,dot_sq,Fintype.sum_prod_type,contract_entry,mul_pow,sq_sqrt hd,
    Finset.mul_sum]
  exact sum_comm

end LogRank.TangentArity.Cut
