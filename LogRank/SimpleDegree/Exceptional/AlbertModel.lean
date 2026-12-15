module
public import LogRank.SimpleDegree.Exceptional.Zorn

/-! Cubic stabilizers on the split Albert space. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups


section Stabilizers

variable (F : Type) [Field F] {V : Type} [AddCommGroup V] [Module F V]

def preserving (f : V → F) : Subgroup (V ≃ₗ[F] V) where
  carrier := {g | ∀ x, f (g x) = f x}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro g h hg hh x
    exact (hg (h x)).trans (hh x)
  inv_mem' := by
    intro g hg x
    exact (hg (g.symm x)).symm.trans (congrArg f (g.apply_symm_apply x))

def preservingPair (f : V → V → F) : Subgroup (V ≃ₗ[F] V) where
  carrier := {g | ∀ x y, f (g x) (g y) = f x y}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh x y
    exact (hg (h x) (h y)).trans (hh x y)
  inv_mem' := by
    intro g hg x y
    change f (g.symm x) (g.symm y) = _
    have hh := hg (g.symm x) (g.symm y)
    rwa [g.apply_symm_apply,g.apply_symm_apply,eq_comm] at hh

def fixing (x : V) : Subgroup (V ≃ₗ[F] V) where
  carrier := {g | g x = x}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    exact (congrArg g hh).trans hg
  inv_mem' := by
    intro g hg
    exact (congrArg g.symm hg.symm).trans (g.symm_apply_apply x)

end Stabilizers

/-- The three diagonal field elements and three octonion entries of
a hermitian three-by-three matrix. -/
abbrev Albert (F : Type) := (F × F × F) × Oct F × Oct F × Oct F

variable {F : Type} [CommRing F]

def albertUnit : Albert F := ((1,1,1),0,0,0)

def octPair (x y : Oct F) : F := octNorm (x+y) - octNorm x - octNorm y

def albertPair : Albert F → Albert F → F
  | ((a,b,c),X,Y,Z), ((d,e,f),U,V,W) =>
    a*d + b*e + c*f + octPair X U + octPair Y V + octPair Z W

def cubic : Albert F → F
  | ((a,b,c),X,Y,Z) =>
    a*b*c - a*octNorm X - b*octNorm Y - c*octNorm Z +
      octTrace (octMul (octMul X Y) Z)

def sharp : Albert F → Albert F
  | ((a,b,c),X,Y,Z) =>
    ((b*c - octNorm X, c*a - octNorm Y, a*b - octNorm Z),
      octConj (octMul Y Z) - a • X, octConj (octMul Z X) - b • Y, octConj (octMul X Y) - c • Z)

def cubicDerivative (x y : Albert F) := albertPair (sharp x) y

/-- Preserve the cubic norm and its directional derivative. Including
the derivative distinguishes the mixed coefficients even in order two. -/
def splitE6 (F : Type) [Field F] : Subgroup (Albert F ≃ₗ[F] Albert F) :=
  preserving F cubic ⊓ preservingPair F cubicDerivative

def splitF4 (F : Type) [Field F] : Subgroup (Albert F ≃ₗ[F] Albert F) :=
  splitE6 F ⊓ fixing F albertUnit

def octMap (σ : F →+* F) : Oct F → Oct F
  | (a,b,u,v) => (σ a, σ b, σ ∘ u, σ ∘ v)

def albertMap (σ : F →+* F) : Albert F → Albert F
  | ((a,b,c),X,Y,Z) =>
    ((σ a,σ b,σ c),octMap σ X, octMap σ Y, octMap σ Z)

/-- Intersect the cubic stabilizer with the isometries of the
sesquilinear form obtained from the trace pairing. The group is
used with an involution of the field. -/
def twistedE6 {F : Type} [Field F] (σ : F →+* F) : Subgroup (Albert F ≃ₗ[F] Albert F) :=
  splitE6 F ⊓ preservingPair F (fun x y => albertPair x (albertMap σ y))

end LogRank.Exceptional
