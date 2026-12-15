module
public import LogRank.SimpleDegree.Exceptional.Zorn
public import Mathlib.Tactic.FinCases

/-! The defining and dual actions exchange vector products. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F]


open Matrix.SpecialLinearGroup

def dual : SL(3,F) →* SL(3,F) where
  toFun g := (g⁻¹).transpose
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' g h := by
    apply Subtype.ext
    simp only [mul_inv_rev, coe_transpose, SpecialLinearGroup.coe_mul, Matrix.transpose_mul]

lemma dual_dual (g : SL(3,F)) : dual (dual g) = g := by
  change ((dual g)⁻¹).transpose = g
  rw [← map_inv]
  change ((g⁻¹)⁻¹).transpose.transpose = g
  rw [inv_inv]
  rfl

abbrev act (g : SL(3,F)) := Matrix.SpecialLinearGroup.toLin' g

lemma preserve_pair (g : SL(3,F)) (x y : Fin 3 → F) :
    act g x ⬝ᵥ act (dual g) y = x ⬝ᵥ y := by
  change ((g : Matrix (Fin 3) (Fin 3) F) *ᵥ x) ⬝ᵥ ((↑(g⁻¹) : Matrix (Fin 3) (Fin 3) F)ᵀ *ᵥ y) = _
  rw [dotProduct_mulVec,vecMul_transpose,mulVec_mulVec,← SpecialLinearGroup.coe_mul,inv_mul_cancel,SpecialLinearGroup.coe_one,one_mulVec]

lemma preserve_pair' (g : SL(3,F)) (x y : Fin 3 → F) :
    act (dual g) x ⬝ᵥ act g y = x ⬝ᵥ y := by
  rw [dotProduct_comm,preserve_pair,dotProduct_comm]

lemma preserve_triple (g : SL(3,F)) (x y z : Fin 3 → F) :
    act g x ⬝ᵥ (act g y ⨯₃ act g z) = x ⬝ᵥ (y ⨯₃ z) := by
  let A : Matrix (Fin 3) (Fin 3) F := g
  have h : Matrix.of ![act g x,act g y,act g z] = Matrix.of ![x,y,z] * Aᵀ := by
    change Matrix.of ![A *ᵥ x, A *ᵥ y, A *ᵥ z] = _
    ext i j
    fin_cases i <;> simp [Matrix.mulVec_apply,dotProduct,Matrix.mul_apply,row,mul_comm]
  rw [triple_product_eq_det,triple_product_eq_det]
  change (Matrix.of ![act g x,act g y,act g z]).det = (Matrix.of ![x,y,z]).det
  rw [h,det_mul,det_transpose,
    show A.det = 1 from g.det_coe,mul_one]

lemma preserve_cross (g : SL(3,F)) (x y : Fin 3 → F) :
    (act g x ⨯₃ act g y) = act (dual g) (x ⨯₃ y) := by
  funext i
  obtain ⟨z,hz⟩ := (act g).surjective (Pi.single i 1)
  have h := (preserve_triple g z x y).trans (preserve_pair g z (x ⨯₃ y)).symm
  simpa [hz] using h

lemma preserve_cross' (g : SL(3,F)) (x y : Fin 3 → F) :
    (act (dual g) x ⨯₃ act (dual g) y) = act g (x ⨯₃ y) := by
  rw [preserve_cross, dual_dual]

end LogRank.Exceptional
