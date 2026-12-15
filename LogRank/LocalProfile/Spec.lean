module

public import LogRank.LinearNormalizer.Target

/-!
# Simple groups among the composition factors of one group
-/

@[expose] public section
noncomputable section
namespace LogRank.LocalProfile
open GroupEntropy Interaction.Clifford LinearNormalizer Finset Subgroup
open Chief Sections MulAction
open scoped Classical Matrix commutatorElement Pointwise

/-- A size dichotomy tested only on composition factors of G, and only
on those admitting a faithful unitary representation of degree at most r². -/
def Condition (G : Type) [Group G] (r : ℕ) (B : ℝ) : Prop :=
  ∀ U : Subgroup G, U.IsSubnormal → ∀ (P : Type) [Group P] [IsSimpleGroup P],
    ¬ IsMulCommutative P → ∀ p : U →* P, Function.Surjective p →
    ∀ (δ : Type) [Fintype δ] [DecidableEq δ] [Nonempty δ] (V : URep P δ),
      Function.Injective V.mat → Fintype.card δ ≤ r^2 →
      Small P B ∨ ∃ k : ℕ, 7 ≤ k ∧ Nonempty (P ≃* alternatingGroup (Fin k))

end LogRank.LocalProfile
