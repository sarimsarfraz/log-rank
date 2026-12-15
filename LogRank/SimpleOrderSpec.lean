module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# A separate finite simple group question

The input concerns ordinary faithful complex unitary representations.
Alternating groups of degree five and six can be covered by a constant.
These are propositions, with no assumed proofs.
-/
@[expose] public section
noncomputable section
namespace LogRank
open Real
open scoped Matrix

/-- A polylogarithmic upper bound away from the alternating groups. -/
def SimpleOrderBound : Prop :=
  ∃ C : ℕ, ∀ (S ι : Type) [Group S] [Finite S] [IsSimpleGroup S]
      [Fintype ι] [DecidableEq ι] [Nonempty ι],
    ¬ IsMulCommutative S →
    ∀ ρ : S →* Matrix ι ι ℂ, Function.Injective ρ → (∀ g, ρ g⁻¹ = (ρ g)ᴴ) →
      log (Nat.card S : ℝ) ≤ (1 + log (2*(Fintype.card ι:ℝ)))^C ∨
        ∃ m : ℕ, 7 ≤ m ∧ Nonempty (S ≃* alternatingGroup (Fin m))

/-- The sharper order estimate used in the balanced draft. -/
def SimpleOrderQuadratic : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (S ι : Type) [Group S] [Finite S] [IsSimpleGroup S]
      [Fintype ι] [DecidableEq ι] [Nonempty ι],
    ¬ IsMulCommutative S →
    ∀ ρ : S →* Matrix ι ι ℂ, Function.Injective ρ → (∀ g, ρ g⁻¹ = (ρ g)ᴴ) →
      log (Nat.card S : ℝ) ≤ K * log (2*(Fintype.card ι:ℝ))^2 ∨
        ∃ m : ℕ, 7 ≤ m ∧ Nonempty (S ≃* alternatingGroup (Fin m))

end LogRank
