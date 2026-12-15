module

public import LogRank.GroupFourier.Counterexample
public import LogRank.GroupTests.Impossible

/-! The restriction inverse theorem for finite-group multiplication matrices. -/
public section
namespace LogRank

theorem group_inverse : GroupInverse := by
  by_contra h
  obtain ⟨X,D,hc⟩ := GroupClosure.model_of_failure h
  exact GroupTests.impossible X D hc

end LogRank
