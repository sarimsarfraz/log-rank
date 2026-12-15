module
public import LogRank.DegreeSpec
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Unbounded alternating, projective linear and symplectic factors

The fields, dimensions and multiplicities may vary from factor to factor.
A separate small-order clause permits additional bounded families.
-/
@[expose] public section
noncomputable section
namespace LogRank
open Matrix Real Subgroup
open scoped Classical MatrixGroups

def LinearFactor (S : Type) [Group S] : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (n : ℕ),
    2 ≤ n ∧ Nonempty (S ≃* ProjectiveSpecialLinearGroup (Fin n) F)

def SymplecticFactor (S : Type) [Group S] : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (n : ℕ),
    Nonempty (S ≃* (symplecticGroup (Fin n) F ⧸ center (symplecticGroup (Fin n) F)))

def ListedFactor (S : Type) [Group S] : Prop :=
  AlternatingFactor S ∨ LinearFactor S ∨ SymplecticFactor S ∨ log (Nat.card S:ℝ) ≤ 10^5

def ListedTwoThirds : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], OnFactors G ListedFactor →
    ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
      (k:ℝ) ≤ exp (10^23 * log (2*((productMatrix f).rank:ℝ))^(2/3:ℝ))

end LogRank
