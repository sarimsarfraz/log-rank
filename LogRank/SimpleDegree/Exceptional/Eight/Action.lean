module
public import LogRank.SimpleDegree.Exceptional.Eight.Cartan
public import Mathlib.Tactic.Module

/-! Simple-root actions on the sign-free adjoint basis, in the convention of Geck §4.10. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Eight
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups


open Root

abbrev Space (F : Type) := Label → F

def h (F : Type) [Field F] (i : Index) : Space F := Pi.basisFun F Label (.inl i)
def v (F : Type) [Field F] (x : Root) : Space F := Pi.basisFun F Label (.inr x)

def coefficient (F : Type) [Field F] (i j : Index) : F :=
  ((weight (simple i) (simple j)).natAbs : F)

variable {F : Type} [Field F]

@[simp] lemma coeff_self (i : Index) : coefficient F i i = 2 := by
  rw [coefficient,weight_self]
  exact Nat.cast_two

/-- The argument a is the positive or negative simple root in position
i. The first summand is the zero weight space. -/
def actionBasis (i : Index) (a : Root) (t : F) : Label → Space F
  | .inl j => h F j + (coefficient F i j * t) • v F a
  | .inr x =>
    if x = -a then v F x + t • h F i + t^2 • v F a
    else if weight a x = -1 then v F x + t • v F (reflect a x)
    else v F x

def action (i : Index) (a : Root) (t : F) : Space F →ₗ[F] Space F :=
  (Pi.basisFun F Label).constr F (actionBasis i a t)

theorem action_h (i j : Index) (a : Root) (t : F) :
    action i a t (h F j) = h F j + (coefficient F i j * t) • v F a := by
  rw [action,h,Module.Basis.constr_basis]
  rfl

theorem action_opposite (i : Index) (a : Root) (t : F) :
    action i a t (v F (-a)) = v F (-a) + t • h F i + t^2 • v F a := by
  rw [action,v,Module.Basis.constr_basis]
  simp [actionBasis,v]

theorem action_step (i : Index) {a x : Root} (ht : weight a x = -1) (t : F) :
    action i a t (v F x) = v F x + t • v F (reflect a x) := by
  have hn : x ≠ -a := fun h => by rw [h,weight_neg,weight_self] at ht; contradiction
  rw [action,v,Module.Basis.constr_basis]
  simp [actionBasis,v,hn,ht]

theorem action_fixed (i : Index) {a x : Root} (ht : 0 ≤ weight a x) (t : F) :
    action i a t (v F x) = v F x := by
  have hn : x ≠ -a := fun h => by rw [h,weight_neg,weight_self] at ht; omega
  rw [action,v,Module.Basis.constr_basis]
  simp [actionBasis,v,hn,show weight a x ≠ -1 by omega]

theorem action_self (i : Index) (a : Root) (t : F) :
    action i a t (v F a) = v F a :=
  action_fixed i (by rw [weight_self]; decide) t

/-- Extensionality on the two parts of the basis. -/
theorem linear_ext {f g : Space F →ₗ[F] Space F}
    (hh : ∀ i, f (h F i) = g (h F i)) (hv : ∀ x, f (v F x) = g (v F x)) :
    f = g :=
  (Pi.basisFun F Label).ext (fun i => by cases i with
    | inl j => exact hh j
    | inr x => exact hv x)


theorem action_zero (i : Index) (a : Root) :
    action i a (0:F) = LinearMap.id := by
  apply linear_ext
  · intro j
    simp [action_h]
  intro x
  rw [action,v,Module.Basis.constr_basis]
  simp [actionBasis,v]

theorem action_comp (i : Index) (a : Root) (s t : F) :
    (action i a s).comp (action i a t) = action i a (s+t) := by
  apply linear_ext
  · intro j
    simp only [LinearMap.comp_apply,action_h,map_add,map_smul,action_self]
    module
  intro x
  rw [LinearMap.comp_apply]
  by_cases hx : x = -a
  · subst x
    simp only [action_opposite,map_add,map_smul,action_h,action_self,coeff_self]
    module
  by_cases ht : weight a x = -1
  · have hr : 0 ≤ weight a (reflect a x) := by rw [weight_reflect_self,ht]; decide
    rw [action_step i ht,map_add,map_smul,action_fixed i hr,
      action_step i ht,action_step i ht]
    module
  have hr : 0 ≤ weight a x := by
    by_cases he : x = a
    · rw [he,weight_self]
      decide
    have := weight_range he hx
    omega
  rw [action_fixed i hr,action_fixed i hr,action_fixed i hr]

/-- Invertibility holds over fields of every characteristic. -/
def unipotent (i : Index) (a : Root) (t : F) : Space F ≃ₗ[F] Space F :=
  LinearEquiv.ofLinearMap (action i a t) (action i a (-t))
    (by rw [action_comp,add_neg_cancel,action_zero])
    (by rw [action_comp,neg_add_cancel,action_zero])

theorem unipotent_apply (i : Index) (a : Root) (t : F) (u : Space F) :
    unipotent i a t u = action i a t u := rfl

theorem unipotent_add (i : Index) (a : Root) (s t : F) :
    unipotent i a (s+t) = unipotent i a s * unipotent i a t := by
  apply LinearEquiv.toLinearMap_injective
  exact (action_comp i a s t).symm

theorem unipotent_injective (i : Index) (a : Root) :
    Function.Injective (unipotent (F := F) i a) := by
  intro s t he
  have hh := congrArg (fun g : Space F ≃ₗ[F] Space F => g (v F (-a)) (.inl i)) he
  simp only [unipotent_apply,action_opposite] at hh
  simpa [v,h,Pi.basisFun_apply] using hh

end LogRank.Exceptional.Eight
