module

public import LogRank.Interaction.Clifford.Basic
public import LogRank.Sections.Basic

/-!
# Simple sections above an irreducible normal subgroup
-/

@[expose] public section
noncomputable section
namespace LogRank.AltSlots
open GroupEntropy Interaction.Clifford Finset Module
open scoped Classical Matrix InnerProductSpace ComplexConjugate

/-- Normalizer estimate for a finite linear group containing an irreducible
normal subgroup. The parameter B bounds the natural log orders of nonabelian
simple sections of the quotient. -/
def NormalizerBound (r : ℕ) (B : ℝ) : Prop :=
  ∀ (D δ : Type) [Group D] [Fintype D] [Fintype δ] [DecidableEq δ] [Nonempty δ]
    (U : URep D δ), Function.Injective U.mat → Fintype.card δ ≤ r →
    ∀ (T : Subgroup D) [T.Normal], (U.restrict T).Scalar → Sections.Small (D ⧸ T) B

end LogRank.AltSlots
