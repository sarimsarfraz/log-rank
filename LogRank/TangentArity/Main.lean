module
public import LogRank.TangentArity.Grouped
public import LogRank.TangentFinish.Main

/-!
# The inverse theorem with polynomial arity

Entropy loss forces a real product witness of bounded arity. The
small-factor variant also identifies a factor with controlled dimension
and records the density cost of making the witness pointwise.
-/

@[expose] public section
namespace LogRank.TangentArity

theorem inverse :
    ∃ B H A : ℕ, 1 ≤ B ∧ 1 ≤ H ∧ 1 ≤ A ∧ Inverse B H A ∧ SmallInverse B H A :=
  inverse_of_grouping Cut.grouping

end LogRank.TangentArity

#print axioms LogRank.TangentArity.inverse
