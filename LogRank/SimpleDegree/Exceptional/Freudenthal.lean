module
public import LogRank.SimpleDegree.Exceptional.AlbertModel

/-! The alternating and integral four-linear forms on the 56-dimensional module. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups


/-- Freudenthal module in the order (α, α', x, x'). -/
abbrev Freudenthal (F : Type) := F × F × Albert F × Albert F

variable {F : Type} [CommRing F]

/-- This bilinear half of the alternating form avoids division by two. -/
def pairing : Freudenthal F → Freudenthal F → F
  | (_,b,X,_), (c,_,_,Y) => albertPair X Y - b*c

def alternating (x y : Freudenthal F) : F := pairing x y - pairing y x

def quarticPart : Freudenthal F → F
  | (a,b,X,Y) => a*cubic X + b*cubic Y - albertPair (sharp X) (sharp Y)

def quartic (x : Freudenthal F) : F := 4 * quarticPart x + pairing x x ^ 2

/-- The coefficient of t₁ t₂ t₃ t₄ in a homogeneous quartic, by
inclusion and exclusion. -/
def polarFour {V : Type} [AddCommGroup V] (q : V → F) (x y z w : V) : F :=
  q (x+y+z+w) - q (x+y+z) - q (x+y+w) - q (x+z+w) - q (y+z+w) +
    q (x+y) + q (x+z) + q (x+w) + q (y+z) + q (y+w) + q (z+w) -
    q x - q y - q z - q w + q 0

def pairTerm (x y z w : Freudenthal F) : F :=
  pairing x y * pairing z w + pairing y x * pairing w z

/-- The integral expansion of the Freudenthal four-linear form in
Garibaldi, Petersson and Racine, §16, formula (16.4). The three
orientations matter. This expression also works in characteristic two. -/
def psi (x y z w : Freudenthal F) : F :=
  polarFour quarticPart x y z w +
    pairTerm x y z w + pairTerm x z w y + pairTerm x w y z

def preservingFour (F : Type) [Field F] {V : Type} [AddCommGroup V] [Module F V]
    (f : V → V → V → V → F) : Subgroup (V ≃ₗ[F] V) where
  carrier := {g | ∀ x y z w, f (g x) (g y) (g z) (g w) = f x y z w}
  one_mem' := fun _ _ _ _ => rfl
  mul_mem' := by
    intro g h hg hh x y z w
    exact (hg (h x) (h y) (h z) (h w)).trans (hh x y z w)
  inv_mem' := by
    intro g hg x y z w
    have hh := hg (g.symm x) (g.symm y) (g.symm z) (g.symm w)
    rw [g.apply_symm_apply,g.apply_symm_apply,g.apply_symm_apply,g.apply_symm_apply] at hh
    exact hh.symm

def splitE7 (F : Type) [Field F] : Subgroup (Freudenthal F ≃ₗ[F] Freudenthal F) :=
  preservingPair F alternating ⊓ preservingFour F psi

end LogRank.Exceptional
