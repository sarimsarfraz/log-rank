module
public import LogRank.DegreeSpec

/-!
# A sufficient condition on multiplication in a finite simple group

This condition involves a single element z of an abelian subgroup.
It mentions no representation, Hilbert space or sign function.
-/
@[expose] public section
noncomputable section
namespace LogRank
open Real
open scoped Classical

def Separated (S : Type) [Group S] (H : Subgroup S) (z : S) (X : Finset S) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ h ∈ H, x * h * x⁻¹ = y * (h*z) * y⁻¹

def ManySeparated (S : Type) [Group S] : Prop :=
  ∃ (H : Subgroup S) (_ : IsMulCommutative H) (z : S) (X : Finset S),
    z ∈ H ∧ z ≠ 1 ∧ X.Nonempty ∧ Separated S H z X ∧
      log (Nat.card S:ℝ) ≤ 10^6 * log (2*(X.card:ℝ))^2

def SeparationAlternative (S : Type) [Group S] : Prop :=
  AlternatingFactor S ∨ ManySeparated S

def SimpleSeparation : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    ¬ IsMulCommutative S → SeparationAlternative S

end LogRank
