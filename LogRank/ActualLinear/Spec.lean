module
public import LogRank.ProductSpec
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Actual finite linear groups, products and extensions

The bounds have no simplicity, field-size or dimension hypothesis.
Each quotient in a series may use its own groups, dimensions and fields.
-/
@[expose] public section
noncomputable section
namespace LogRank.ActualLinear
open Real Subgroup Matrix.SpecialLinearGroup
open scoped Classical MatrixGroups

def RankBound (G : Type) [Group G] : Prop :=
  ∀ [Fintype G] (f : G → Bool), ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
    (k:ℝ) ≤ exp (10^23 * log (2*((productMatrix f).rank:ℝ))^(2/3:ℝ))

def LinearTwoThirds : Prop :=
  ∀ (n F : Type) [Fintype n] [DecidableEq n] [Field F] [Finite F],
    RankBound (GL n F) ∧
    RankBound (Matrix.SpecialLinearGroup n F) ∧
    RankBound (GL n F ⧸ center (GL n F)) ∧
    RankBound (Matrix.ProjectiveSpecialLinearGroup n F)

/-- Any quotient of a subgroup between SL and GL, or a solvable group. -/
def Piece (G : Type) [Group G] : Prop :=
  Group.IsSolvable G ∨
    ∃ (n F : Type) (_ : Fintype n) (_ : DecidableEq n) (_ : Field F) (_ : Finite F)
      (H : Subgroup (GL n F)), toGL.range ≤ H ∧ ∃ p : H →* G, Function.Surjective p

/-- A quotient of a subdirect product, with all component maps explicit. -/
def Layer (P : GroupProperty) (G : Type) [Group G] : Prop :=
  ∃ (Q I : Type) (_ : Group Q) (_ : Finite Q) (_ : Finite I)
    (S : I → Type) (_ : ∀ i, Group (S i)) (q : ∀ i, Q →* S i),
    (∀ i, P (S i)) ∧ (∀ i, Function.Surjective (q i)) ∧
    (∀ x : Q, (∀ i, q i x = 1) → x = 1) ∧ ∃ p : Q →* G, Function.Surjective p

/-- Each step is normal in the next one, witnessed by the specified kernel. -/
def SeriesWith (P : GroupProperty) (G : Type) [Group G] : Prop :=
  ∃ (l : ℕ) (N : ℕ → Subgroup G), N 0 = ⊥ ∧ N l = ⊤ ∧
    ∀ i < l, N i ≤ N (i+1) ∧
      ∃ (Q : Type) (_ : Group Q) (p : N (i+1) →* Q),
        Function.Surjective p ∧ p.ker = (N i).subgroupOf (N (i+1)) ∧ P Q

def ProductTwoThirds : Prop :=
  ∀ (I : Type) [Finite I] (S : I → Type) [∀ i, Group (S i)] [∀ i, Finite (S i)],
    (∀ i, Piece (S i)) → RankBound (∀ i, S i)

def SeriesTwoThirds : Prop :=
  ∀ (G : Type) [Group G] [Finite G], SeriesWith (Layer Piece) G → RankBound G

end LogRank.ActualLinear
