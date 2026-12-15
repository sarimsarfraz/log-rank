module
public import LogRank.PPTReflection.Trace
public import LogRank.PPTHilbert.Pairing
public import LogRank.PPTHilbert.Transpose

/-! Testing the two edges in incompatible index orders. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Reflection
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Square (step step_zero step_flow delta halves reverse)

variable {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Fintype M] [Fintype N] [DecidableEq K] [DecidableEq L] [DecidableEq M] [DecidableEq N]

variable {G : State K} {W : State L} {V : State M} {R : State N}
    {D : I → Matrix L K ℂ} {E : I → Matrix N M ℂ}
    {Z : J → Matrix M K ℂ} {Y : J → Matrix N L ℂ}

def reference (G : State K) (D : I → Matrix L K ℂ) (Z : J → Matrix M K ℂ)
    (T : Mat (I × J)) (z : ℂ) :=
  (pairing (pt T)ᵀ (rightA G D Z z) (rightA G D Z z)).re

namespace Data
variable (q : Data G W V R D E Z Y) {z : ℂ} {T : Mat (I × J)}
include q

lemma left_error (ht : Test T) (hz : z.re = 0) :
    ∃ a : ℝ, ‖eval G W V R D E Z Y T z - a‖^2 ≤ 2*(1-(energy G W V R D E Z Y z).re) := by
  have he := pairing_deficit ht.1 ht.2.1 _ _ (q.leftA_mass hz) (q.leftB_mass hz)
  simp only [eval,q.left_eq hz,q.left_energy hz]
  exact ⟨_,he⟩

lemma right_error (ht : Test T) (hz : z.re = 1/2) :
    ‖eval G W V R D E Z Y T z - reference G D Z T z‖^2 ≤ 2*(1-(energy G W V R D E Z Y z).re) := by
  have he := pairing_deficit ht.flip.1 ht.flip.2 _ _ (q.rightA_mass hz) (q.rightB_mass hz)
  have heq : eval G W V R D E Z Y T z = pairing (pt T)ᵀ (rightA G D Z z) (rightB W V R E Y z) := by
    rw [eval,reorder]
    simp only [q.right_eq hz,pairing,transpose_apply,pt,of_apply]
  rw [heq,q.right_energy hz]
  exact he
end Data

end LogRank.PPT.Reflection
