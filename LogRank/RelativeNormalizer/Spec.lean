module

public import LogRank.Imprimitive.Spec
public import LogRank.PermNormalizer.PrimitiveSpec

/-!
# Quotients above subgroups with a prescribed composition profile
-/

@[expose] public section
noncomputable section
namespace LogRank.RelativeNormalizer
open GroupEntropy Interaction.Clifford LinearNormalizer Finset Subgroup
open Chief Sections MulAction Imprimitive
open scoped Classical Matrix commutatorElement

/-- Budget for passing to subgroups of index at most r. -/
def lowBudget (r : ℕ) (B : ℝ) := B + 10^10 * (1 + Real.log (r:ℝ))^4

/-- A section bound on the quotient above a normal irreducible subgroup
under an assumption only on the composition factors of that subgroup. -/
def Bound (r : ℕ) (B C : ℝ) : Prop :=
  ∀ (D δ : Type) [Group D] [Fintype D] [Fintype δ] [DecidableEq δ] [Nonempty δ]
    (U : URep D δ), Function.Injective U.mat → Fintype.card δ ≤ r →
    ∀ (T : Subgroup D) [T.Normal], (U.restrict T).Scalar → Profile T B → Small (D ⧸ T) C

def PrimitiveLinear (r : ℕ) (B C : ℝ) : Prop :=
  ∀ {D δ : Type} [Group D] [Fintype D] [Fintype δ] [DecidableEq δ] [Nonempty δ]
    {U : URep D δ}, Function.Injective U.mat → Fintype.card δ ≤ r → Primitive U →
    ∀ (T : Subgroup D) [T.Normal], (U.restrict T).Scalar → Profile T B → Small (D ⧸ T) C

def PrimitivePerm (r : ℕ) (B C : ℝ) : Prop :=
  ∀ (D α : Type) [Group D] [Finite D] [Fintype α] [Nonempty α]
    [MulAction D α] [FaithfulSMul D α] [MulAction.IsPreprimitive D α],
    Fintype.card α ≤ r → ∀ (T : Subgroup D) [T.Normal] [MulAction.IsPretransitive T α],
      Profile T B → Small (D ⧸ T) C

/-- Profile preserved on every affordable subgroup. -/
def Stable (r : ℕ) (B : ℝ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Profile G B →
    ∀ H : Subgroup G, H.index ≤ r → Profile H B

end LogRank.RelativeNormalizer
