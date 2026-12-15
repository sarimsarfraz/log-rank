module
public import LogRank.Interaction.Tensor.Step

/-! A tensor restriction step with a specified test subgroup. -/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

open GroupEntropy Interaction.Solvable Interaction.Tensor
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def Branch (a : URep G α) (b : URep G β) (M : Subgroup G) (m : ℝ) (R : ℕ) : Prop :=
  Certifies a b M m ∨
    ∃ (J : Subgroup G) (i j : ℕ) (c : URep J (Fin i)) (d : URep J (Fin j)),
      2 ≤ J.index ∧ 0 < i ∧ 0 < j ∧
      J.index * i = Fintype.card α ∧ J.index * j = Fintype.card β ∧
      c.Scalar ∧ d.Scalar ∧ OrderBound c R ∧ OrderBound d R ∧ Transfers a b M m c d

end LogRank.Sections
