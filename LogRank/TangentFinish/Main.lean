module
public import LogRank.TangentFinish.Inverse
public import LogRank.TangentFinish.Moment

/-! Reduction of both arity statements to the single grouping estimate. -/
@[expose] public section
namespace LogRank.TangentArity

theorem inverse_of_grouping (h : Cut.Grouping) :
    ∃ B H A : ℕ, 1 ≤ B ∧ 1 ≤ H ∧ 1 ≤ A ∧ Inverse B H A ∧ SmallInverse B H A :=
  Cut.inverse_of_right (Cut.right_of_grouping h)

end LogRank.TangentArity
