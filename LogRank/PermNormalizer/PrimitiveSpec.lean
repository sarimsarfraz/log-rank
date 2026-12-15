module
public import LogRank.PermNormalizer.Spec
public import Mathlib.GroupTheory.GroupAction.Primitive

/-! Inputs for induction on a permutation domain. -/

@[expose] public section
noncomputable section
namespace LogRank.PermNormalizer
open Subgroup Chief Sections LinearNormalizer MulAction Real
open scoped Classical commutatorElement

variable {D α : Type} [Group D] {r : ℕ} {B : ℝ}

def PrimitiveBound (r : ℕ) (C : ℝ) : Prop :=
  ∀ (D α : Type) [Group D] [Finite D] [Fintype α] [Nonempty α]
    [MulAction D α] [FaithfulSMul D α] [MulAction.IsPreprimitive D α],
    Fintype.card α ≤ r →
    ∀ (T : Subgroup D) [T.Normal] [MulAction.IsPretransitive T α], Small (D ⧸ T) C

def PrimitiveProfile (r : ℕ) (C : ℝ) : Prop :=
  ∀ (D α : Type) [Group D] [Finite D] [Fintype α] [Nonempty α]
    [MulAction D α] [FaithfulSMul D α] [MulAction.IsPreprimitive D α],
    Fintype.card α ≤ r → Profile D C

end LogRank.PermNormalizer
