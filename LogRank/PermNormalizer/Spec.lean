module
public import LogRank.LinearNormalizer.Spec
public import LogRank.Chief.Projection

/-! Finite permutation groups and quotients above transitive normal subgroups. -/

@[expose] public section
noncomputable section
namespace LogRank.PermNormalizer
open Subgroup Chief Sections LinearNormalizer MulAction Real
open scoped Classical commutatorElement

variable {D α : Type} [Group D] {r : ℕ} {B : ℝ}

abbrev budget := primitiveBudget

/-- All nonabelian simple sections of the quotient are small. -/
def QuotientBound (r : ℕ) (C : ℝ) : Prop :=
  ∀ (D α : Type) [Group D] [Finite D] [Fintype α] [Nonempty α]
    [MulAction D α] [FaithfulSMul D α], Fintype.card α ≤ r →
    ∀ (T : Subgroup D) [T.Normal] [MulAction.IsPretransitive T α], Small (D ⧸ T) C

/-- Every nonabelian simple composition factor is small or alternating. -/
def ProfileBound (r : ℕ) (C : ℝ) : Prop :=
  ∀ (D α : Type) [Group D] [Finite D] [Fintype α] [Nonempty α]
    [MulAction D α] [FaithfulSMul D α], Fintype.card α ≤ r → Profile D C

end LogRank.PermNormalizer
