module
public import LogRank.PPTSites.Sites
public import LogRank.PPTFlags.Basic

/-! Partial transposes on all individual sites within each group. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sites
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X A I J : Type} {B S R : X → Type}

/-- The flag is part of its own site. -/
abbrev Flagged {X : Type} (B : X → Type) := fun j => Flags.Site (B j)

/-- Each bit selects one transpose, independently of the group. -/
abbrev Mask {X : Type} (S : X → Type) := Coords (fun _ => Bool) S

def blank (S : X → Type) : Mask S := fun _ _ => false

def invert (z : Mask S) : Mask S := fun j s => !(z j s)

def toggle (z w : Mask S) : Mask S := fun j s => xor (z j s) (w j s)

def mix (z : Mask S) (x y : System A B S) : System A B S :=
  (x.1,fun j s => if z j s then y.2 j s else x.2 j s)

def partialTranspose (z : Mask S) (T : Mat (System A B S)) : Mat (System A B S) :=
  Matrix.of fun x y => T (mix z x y) (mix z y x)

/-- A tensor decomposition whose second register is exactly the sites
selected for partial transposition. -/
def Matches (z : Mask S) (e : I × J ≃ System A B S) : Prop :=
  ∀ x y : I × J, e (x.1,y.2) = mix z (e x) (e y)

variable [Fintype A] [Fintype I] [Fintype J] [Fintype X] [DecidableEq X]
  [∀ j, Fintype (B j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]

def FullTest (T : Mat (System A B S)) : Prop :=
  T.IsHermitian ∧ ∀ z : Mask S, Contraction (partialTranspose z T)

end LogRank.PPT.Sites

