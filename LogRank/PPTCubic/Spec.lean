module
public import LogRank.PPTPacking.Main
public import LogRank.PPTWeighted.Main

/-!
# Directional control of a fourth-order interpolation witness
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Cubic
open Packing Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I J X : Type} [Fintype I] [Fintype J]

def Bounded (D : Matrix I J ℂ) (B : ℝ) :=
  ∀ w, ∑ i, ‖(D *ᵥ w) i‖^2 ≤ B^2 * ∑ j, ‖w j‖^2

/-- Insert the vector in the first tensor slot. -/
def place (u : I → ℝ) : Matrix (I × I) I ℂ :=
  Matrix.of fun p i => if p.2 = i then (u p.1:ℂ) else 0

def sectionAt (T : Mat (I × I)) (u : I → ℝ) := T * place u

/-- A symmetric tensor fixing the requested squares. Only its actions
on the subspaces u x ⊗ H must be bounded. -/
structure Witness (u : X → I → ℝ) (T : Mat (I × I)) (B : ℝ) : Prop where
  unit : ∀ x, UnitVec (u x)
  herm : T.IsHermitian
  pt_eq : pt T = T
  middle : Middle T
  fix : ∀ x, T *ᵥ square (u x) = square (u x)
  bound : ∀ x, Bounded (sectionAt T (u x)) B

def realVec (u : I → ℝ) : I → ℂ := fun i => ↑(u i)

def tensor (u v : I → ℝ) : I × I → ℂ := fun p => ↑(u p.1) * (v p.2:ℂ)

lemma place_apply (u : I → ℝ) (w : I → ℂ) (p : I × I) :
    (place u *ᵥ w) p = u p.1 * w p.2 := by
  simp only [place,Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,zero_mul,sum_ite_eq,
    mem_univ,ite_true]

lemma place_real (u v : I → ℝ) : place u *ᵥ realVec v = tensor u v :=
  funext fun p => place_apply _ _ p

lemma remove (u : I → ℝ) (w : I × I → ℂ) (j : I) :
    ((place u)ᴴ *ᵥ w) j = ∑ i, u i * w (i,j) := by
  simp only [place,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    conjTranspose_apply,Matrix.of_apply,Complex.star_def,apply_ite (starRingEnd ℂ),
    Complex.conj_ofReal,map_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

lemma remove_tensor (u v w : I → ℝ) :
    (place u)ᴴ *ᵥ tensor v w = (∑ i, u i * v i) • realVec w := by
  ext j
  rw [remove]
  simp only [tensor,realVec,Pi.smul_apply,Complex.real_smul,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.sum_mul,mul_assoc]

lemma remove_square (u v : I → ℝ) :
    (place u)ᴴ *ᵥ square v = (∑ i, u i * v i) • realVec v := remove_tensor _ _ _

lemma sectionAt_apply (T : Mat (I × I)) (u : I → ℝ) (p : I × I) (j : I) :
    sectionAt T u p j = ∑ i, T p (i,j) * u i := by
  simp only [sectionAt,place,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.of_apply,
    mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]

lemma place_state (u : I → ℝ) (A : Mat I) :
    place u * A * (place u)ᴴ = ray u ⊗ₖ A := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [place,Matrix.mul_apply,conjTranspose_apply,Matrix.of_apply,ite_mul,mul_ite,
    zero_mul,mul_zero,sum_ite_eq,mem_univ,ite_true,ray_apply,kroneckerMap_apply,
    Complex.star_def,apply_ite (starRingEnd ℂ),Complex.conj_ofReal,map_zero]
  ring

end LogRank.PPT.Cubic
