module
public import LogRank.DegreeSpec

/-!
# Few conjugacy classes on a difference set

X and T are finite sets of group elements. The set X may be arbitrary.
The nonidentity elements of X⁻¹X must be conjugate to elements of T.
-/
@[expose] public section
noncomputable section
namespace LogRank
open Real
open scoped Classical

def DifferenceCover {S : Type} [Group S] (X T : Finset S) : Prop :=
  1 ∉ T ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ t ∈ T, IsConj (x⁻¹*y) t

def FewDifferences (S : Type) [Group S] : Prop :=
  ∃ X T : Finset S, X.Nonempty ∧ T.Nonempty ∧ DifferenceCover X T ∧
    log (Nat.card S:ℝ) * (T.card:ℝ)^2 ≤ 250000 * log (X.card:ℝ)^2

def DifferenceAlternative (S : Type) [Group S] : Prop :=
  AlternatingFactor S ∨ FewDifferences S

def SimpleDifferenceBound : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    ¬ IsMulCommutative S → DifferenceAlternative S

end LogRank
