module

public import LogRank.ActualLinear.Spec
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Finite symplectic groups, similitudes, products and extensions
-/

@[expose] public section
noncomputable section
namespace LogRank.ActualSymplectic
open Matrix Subgroup Finset
open scoped Classical Matrix commutatorElement

open ActualLinear
open scoped MatrixGroups

def Scales {n F : Type} [Fintype n] [DecidableEq n] [Field F]
    (A : GL (n ⊕ n) F) (t : Fˣ) : Prop :=
  A.val * J n F * A.valᵀ = t.val • J n F

/-- A subgroup between the symplectic group and its group of similitudes. -/
def Interval {n F : Type} [Fintype n] [DecidableEq n] [Field F]
    (H : Subgroup (GL (n ⊕ n) F)) : Prop :=
  (∀ A, Scales A 1 → A ∈ H) ∧ (∀ A ∈ H, ∃ t, Scales A t)

def SymplecticTwoThirds : Prop :=
  ∀ (n F : Type) [Fintype n] [DecidableEq n] [Field F] [Finite F],
    RankBound (symplecticGroup n F) ∧
    RankBound (symplecticGroup n F ⧸ center (symplecticGroup n F)) ∧
    ∀ H : Subgroup (GL (n ⊕ n) F), Interval H → RankBound H ∧ RankBound (H ⧸ center H)

/-- Quotients of the linear or symplectic families, including arbitrary
determinant or multiplier restrictions, and solvable groups. -/
def Packet (G : Type) [Group G] : Prop :=
  Piece G ∨ ∃ (n F : Type) (_ : Fintype n) (_ : DecidableEq n) (_ : Field F) (_ : Finite F)
    (H : Subgroup (GL (n ⊕ n) F)), Interval H ∧ ∃ p : H →* G, Function.Surjective p

def ProductTwoThirds : Prop :=
  ∀ (I : Type) [Finite I] (S : I → Type) [∀ i, Group (S i)] [∀ i, Finite (S i)],
    (∀ i, Packet (S i)) → RankBound (∀ i, S i)

def SeriesTwoThirds : Prop :=
  ∀ (G : Type) [Group G] [Finite G], SeriesWith (Layer Packet) G → RankBound G

end LogRank.ActualSymplectic
