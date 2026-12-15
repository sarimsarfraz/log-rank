module
public import LogRank.LinearNormalizer.Spec
public import LogRank.Chief.Profile

/-! Primitive linear inputs for the block argument. -/
@[expose] public section
noncomputable section
namespace LogRank.LinearNormalizer
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical commutatorElement Matrix ComplexConjugate


def PrimitiveBound (r : ℕ) (B : ℝ) : Prop :=
  ∀ {D δ : Type} [Group D] [Fintype D] [Fintype δ] [DecidableEq δ] [Nonempty δ]
    {U : URep D δ}, Function.Injective U.mat → Fintype.card δ ≤ r → Primitive U →
    ∀ (T : Subgroup D) [T.Normal], (U.restrict T).Scalar → Sections.Small (D ⧸ T) B

def PrimitiveProfile (r : ℕ) (B : ℝ) : Prop :=
  ∀ {D δ : Type} [Group D] [Fintype D] [Fintype δ] [DecidableEq δ] [Nonempty δ]
    {U : URep D δ}, Function.Injective U.mat → Fintype.card δ ≤ r → Primitive U →
    Chief.Profile D B

end LogRank.LinearNormalizer
