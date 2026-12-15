module
public import LogRank.TangentCoarse.Conditional
public import LogRank.TangentArity.Main
public import LogRank.TangentOptimize.Main

/-!
# Coarse tangent search from the inverse theorem and the optimizer
-/

@[expose] public section
namespace LogRank.TangentCoarse

theorem search : ∃ C : ℝ, 1 ≤ C ∧ ∃ L B H : ℕ, Search C L B H :=
  search_from TangentArity.inverse TangentOptimize.optimize

end LogRank.TangentCoarse

#print axioms LogRank.TangentCoarse.search
