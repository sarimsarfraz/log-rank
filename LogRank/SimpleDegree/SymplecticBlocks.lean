module
public import LogRank.SimpleDegree.Cover
public import Mathlib.LinearAlgebra.SymplecticGroup

/-! Two embeddings of special linear groups in symplectic groups. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical Matrix ComplexConjugate

variable {n F ι : Type} [Fintype n] [DecidableEq n] [Field F] [Fintype ι] [DecidableEq ι]


open Matrix

def symplecticBlock (A : SpecialLinearGroup n F) : Matrix (n ⊕ n) (n ⊕ n) F :=
  fromBlocks A.val 0 0 (A⁻¹).valᵀ

lemma symplecticBlock_mem (A : SpecialLinearGroup n F) :
    symplecticBlock A ∈ symplecticGroup n F := by
  have h₁ : A.val * (A⁻¹).val = 1 := by
    rw [← SpecialLinearGroup.coe_mul,mul_inv_cancel,SpecialLinearGroup.coe_one]
  have h₂ : (A⁻¹).valᵀ * A.valᵀ = 1 := by rw [← transpose_mul,h₁,transpose_one]
  rw [SymplecticGroup.mem_iff]
  simp only [symplecticBlock,J,fromBlocks_multiply,fromBlocks_transpose,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,neg_zero,Matrix.mul_one,
    Matrix.mul_neg,Matrix.neg_mul,transpose_zero,transpose_transpose,h₁,h₂]

def slToSp (n F : Type) [Fintype n] [DecidableEq n] [Field F] :
    SpecialLinearGroup n F →* symplecticGroup n F where
  toFun a := ⟨symplecticBlock a,symplecticBlock_mem a⟩
  map_one' := by
    apply Subtype.ext
    change symplecticBlock (1 : SpecialLinearGroup n F) = 1
    simp [symplecticBlock]
  map_mul' a b := by
    apply Subtype.ext
    change symplecticBlock (a*b) = symplecticBlock a * symplecticBlock b
    simp only [symplecticBlock,_root_.mul_inv_rev,SpecialLinearGroup.coe_mul,transpose_mul,
      fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]

lemma slToSp_injective (n F : Type) [Fintype n] [DecidableEq n] [Field F] :
    Function.Injective (slToSp n F) := by
  intro a b h
  have he : symplecticBlock a = symplecticBlock b := congrArg Subtype.val h
  exact Subtype.ext (fromBlocks_inj.mp he).1

open scoped MatrixGroups

def symplecticPlane (n : Type) [DecidableEq n] (A : SL(2,F)) : Matrix (n ⊕ n) (n ⊕ n) F :=
  fromBlocks (A.val 0 0 • (1 : Matrix n n F)) (A.val 0 1 • (1 : Matrix n n F))
    (A.val 1 0 • (1 : Matrix n n F)) (A.val 1 1 • (1 : Matrix n n F))

lemma symplecticPlane_mem (n : Type) [Fintype n] [DecidableEq n] (A : SL(2,F)) :
    symplecticPlane n A ∈ symplecticGroup n F := by
  have hdet := A.property
  rw [det_fin_two] at hdet
  rw [SymplecticGroup.mem_iff]
  simp only [symplecticPlane,J,fromBlocks_multiply,fromBlocks_transpose,
    Matrix.mul_zero,zero_add,add_zero,Matrix.mul_one,
    Matrix.mul_neg,transpose_smul,transpose_one,Matrix.mul_smul,smul_smul,← neg_smul,← add_smul]
  rw [fromBlocks_inj]
  constructor
  · rw [show _ + _ = (0:F) by ring,zero_smul]
  refine ⟨?_,?_,?_⟩
  · rw [show _ + _ = (-1:F) by linear_combination -hdet,neg_one_smul]
  · rw [show _ + _ = (1:F) by linear_combination hdet,one_smul]
  rw [show _ + _ = (0:F) by ring,zero_smul]

def slTwoToSp (n F : Type) [Fintype n] [DecidableEq n] [Field F] :
    SL(2,F) →* symplecticGroup n F where
  toFun a := ⟨symplecticPlane n a,symplecticPlane_mem n a⟩
  map_one' := by
    apply Subtype.ext
    change symplecticPlane n (1 : SL(2,F)) = 1
    simp [symplecticPlane]
  map_mul' a b := by
    apply Subtype.ext
    change symplecticPlane n (a*b) = symplecticPlane n a * symplecticPlane n b
    simp only [symplecticPlane,SpecialLinearGroup.coe_mul,fromBlocks_multiply,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,add_smul,mul_comm]

lemma slTwoToSp_injective (n F : Type) [Fintype n] [DecidableEq n] [Nonempty n] [Field F] :
    Function.Injective (slTwoToSp n F) := by
  intro a b h
  have he : symplecticPlane n a = symplecticPlane n b := congrArg Subtype.val h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fromBlocks_inj.mp he
  ext i j
  fin_cases i <;> fin_cases j
  · exact smul_left_injective F one_ne_zero h₁
  · exact smul_left_injective F one_ne_zero h₂
  · exact smul_left_injective F one_ne_zero h₃
  exact smul_left_injective F one_ne_zero h₄

end LogRank.SimpleDegree
