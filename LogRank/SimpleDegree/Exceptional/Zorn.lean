module
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! The automorphism group of the split octonions, in Zorn coordinates. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups


section Stabilizers

variable (F : Type) [Field F] {V : Type} [AddCommGroup V] [Module F V]

def algebraAutomorphisms (mul : V → V → V) : Subgroup (V ≃ₗ[F] V) where
  carrier := {g | ∀ x y, g (mul x y) = mul (g x) (g y)}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh x y
    change g (h (mul x y)) = mul (g (h x)) (g (h y))
    rw [hh,hg]
  inv_mem' := by
    intro g hg x y
    change g.symm (mul x y) = mul (g.symm x) (g.symm y)
    apply g.injective
    rw [g.apply_symm_apply,hg,g.apply_symm_apply,g.apply_symm_apply]

end Stabilizers

/-- Two scalars and the upper and lower three-vectors of a Zorn matrix. -/
abbrev Oct (F : Type) := F × F × (Fin 3 → F) × (Fin 3 → F)

variable {F : Type} [CommRing F]

def octMul : Oct F → Oct F → Oct F
  | (a,b,u,v), (c,d,w,z) =>
    (a*c + u ⬝ᵥ z, b*d + v ⬝ᵥ w,
      a • w + d • u - (v ⨯₃ z), c • v + b • z + (u ⨯₃ w))

def octNorm : Oct F → F | (a,b,u,v) => a*b - u ⬝ᵥ v

def octTrace : Oct F → F | (a,b,_,_) => a+b

def octConj : Oct F → Oct F | (a,b,u,v) => (b,a,-u,-v)

/-- Full linear automorphism group of the split octonion multiplication. -/
def splitG2 (F : Type) [Field F] : Subgroup (Oct F ≃ₗ[F] Oct F) :=
  algebraAutomorphisms F octMul

end LogRank.Exceptional
