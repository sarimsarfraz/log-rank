module

public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The canonical alternating form and its matrix action
-/

@[expose] public section
noncomputable section
namespace LogRank.ActualSymplectic
open Matrix Subgroup Finset
open scoped Classical Matrix commutatorElement

variable {n F : Type} [Fintype n] [DecidableEq n] [Field F]

abbrev Vec (n F : Type) := (n ⊕ n) → F

def B (x y : Vec n F) : F := x ⬝ᵥ J n F *ᵥ y

variable (x y z : Vec n F) (a : F)

lemma B_formula : B x y = ∑ i, (x (.inr i) * y (.inl i) - x (.inl i) * y (.inr i)) := by
  simp only [B,J,fromBlocks_mulVec,zero_mulVec,neg_mulVec,one_mulVec,zero_add,
    add_zero,dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Pi.neg_apply,Function.comp_apply,mul_neg,sum_neg_distrib,sum_sub_distrib]
  abel

@[simp] lemma B_self : B x x = 0 := by
  rw [B_formula]
  exact sum_eq_zero fun _ _ => sub_eq_zero.mpr (mul_comm _ _)

lemma B_swap : B x y = -B y x := by
  rw [B_formula,B_formula,← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

@[simp] lemma B_add : B (x+y) z = B x z + B y z := by rw [B,add_dotProduct]; rfl
@[simp] lemma B_add' : B x (y+z) = B x y + B x z := by rw [B,mulVec_add,dotProduct_add]; rfl
@[simp] lemma B_sub : B (x-y) z = B x z - B y z := by rw [B,sub_dotProduct]; rfl
@[simp] lemma B_sub' : B x (y-z) = B x y - B x z := by rw [B,mulVec_sub,dotProduct_sub]; rfl
@[simp] lemma B_smul : B (a • x) y = a * B x y := by rw [B,smul_dotProduct]; rfl
@[simp] lemma B_smul' : B x (a • y) = a * B x y := by rw [B,mulVec_smul,dotProduct_smul]; rfl
@[simp] lemma B_zero : B (0 : Vec n F) x = 0 := by simp [B]
@[simp] lemma B_zero' : B x 0 = 0 := by simp [B]

lemma B_ext {x y : Vec n F} (h : ∀ z, B x z = B y z) : x = y := by
  ext i
  have he := h (J n F *ᵥ Pi.single i 1)
  simpa only [B,mulVec_mulVec,J_squared,neg_mulVec,one_mulVec,
    dotProduct_neg,dotProduct_single,mul_one,neg_inj] using he

lemma pair_ne {x : Vec n F} (h : x ≠ 0) : ∃ y, B x y ≠ 0 := by
  by_contra! he
  exact h (B_ext fun z => (he z).trans (B_zero z).symm)

def act (g : symplecticGroup n F) (x : Vec n F) := g.val *ᵥ x

variable (g h : symplecticGroup n F)

lemma act_ext {g h : symplecticGroup n F} (he : ∀ x, act g x = act h x) : g = h :=
  Subtype.ext (Matrix.ext_iff_mulVec.mpr he)

@[simp] lemma act_mul : act (g*h) x = act g (act h x) := (mulVec_mulVec _ _ _).symm
@[simp] lemma act_one : act 1 x = x := one_mulVec _
@[simp] lemma act_add : act g (x+y) = act g x + act g y := mulVec_add _ _ _
@[simp] lemma act_sub : act g (x-y) = act g x - act g y := mulVec_sub _ _ _
@[simp] lemma act_smul : act g (a • x) = a • act g x := mulVec_smul _ _ _
@[simp] lemma act_zero : act g 0 = 0 := mulVec_zero _

lemma form_mul (A : Matrix (n ⊕ n) (n ⊕ n) F) :
    B (A *ᵥ x) (A *ᵥ y) = x ⬝ᵥ (Aᵀ * J n F * A) *ᵥ y := by
  rw [B,← vecMul_transpose A x,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,
    Matrix.mul_assoc]

@[simp] lemma B_act : B (act g x) (act g y) = B x y := by
  rw [act,act,form_mul,SymplecticGroup.mem_iff'.mp g.property]
  rfl

lemma mem_of_B {A : Matrix (n ⊕ n) (n ⊕ n) F}
    (h : ∀ x y : Vec n F, B (A *ᵥ x) (A *ᵥ y) = B x y) : A ∈ symplecticGroup n F := by
  apply SymplecticGroup.mem_iff'.mpr
  apply Matrix.ext_iff_mulVec.mpr
  intro y
  ext i
  have he := h (Pi.single i 1) y
  rw [form_mul,B,single_dotProduct,single_dotProduct,one_mul,one_mul] at he
  exact he

end LogRank.ActualSymplectic
