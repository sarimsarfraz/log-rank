module

public import LogRank.LinearNormalizer.Target
public import LogRank.PermNormalizer.Spec

/-!
# Linear profile bound
-/

@[expose] public section
noncomputable section
namespace LogRank.Imprimitive
open GroupEntropy Interaction.Clifford LinearNormalizer Finset Subgroup
open scoped Classical Matrix commutatorElement

/-- Every nonabelian simple composition factor of a finite linear group
of degree at most r is either small or a large alternating group. -/
def ProfileBound (r : ℕ) (B : ℝ) : Prop :=
  ∀ (D δ : Type) [Group D] [Fintype D] [Fintype δ] [DecidableEq δ] [Nonempty δ]
    (U : URep D δ), Function.Injective U.mat → Fintype.card δ ≤ r → Chief.Profile D B

end LogRank.Imprimitive
