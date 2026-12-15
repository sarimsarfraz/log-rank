module
public import LogRank.AltSlots.NormalizerSpec
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! A simple-group input and the primitive normalizer estimate. -/
@[expose] public section
noncomputable section
namespace LogRank.LinearNormalizer
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical commutatorElement Matrix ComplexConjugate


/-- The simple-group size dichotomy in degree at most the square of r. -/
def Dichotomy (r : ℕ) (B : ℝ) : Prop :=
  ∀ (P δ : Type) [Group P] [Finite P] [IsSimpleGroup P]
    [Fintype δ] [DecidableEq δ] [Nonempty δ],
    ¬ IsMulCommutative P → ∀ U : URep P δ, Function.Injective U.mat →
    Fintype.card δ ≤ r^2 → Sections.Small P B ∨
      ∃ k : ℕ, 7 ≤ k ∧ Nonempty (P ≃* alternatingGroup (Fin k))

/-- Only the isotypic consequence of linear primitivity is needed here. -/
def Primitive {D δ : Type} [Group D] [Fintype D] [Fintype δ] [DecidableEq δ]
    (U : URep D δ) : Prop :=
  ∀ (H : Subgroup D) [H.Normal] (A : Type) [Fintype A] (P : Table H A),
    (Interaction.Clifford.types P U).card ≤ 1

def primitiveBudget (r : ℕ) (B : ℝ) : ℝ :=
  10^5 * (1 + B + log (r:ℝ))^5

end LogRank.LinearNormalizer
