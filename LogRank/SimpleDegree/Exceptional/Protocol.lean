module
public import LogRank.SimpleDegree.Exceptional.Factors
public import LogRank.Structural

/-! Uniform bounds on mixtures of the concrete families. -/
@[expose] public section
noncomputable section
namespace LogRank

theorem ConcreteFactor.quadratic {S : Type} [Group S] (h : ConcreteFactor S) :
    QuadraticOrAlt S := by
  rcases h with h | h
  · exact h.quadratic
  exact Or.inr h.quadratic

theorem concrete_two_thirds : ConcreteTwoThirds := by
  intro G _ _ h
  apply structural_two_thirds G
  exact fun H hh S _ _ hn p hp => (h H hh S hn p hp).structural

/-- The coverage statement is an explicit, separate input. -/
theorem finite_group_of_concrete_classification (h : ConcreteClassification) :
    FiniteGroupTwoThirds :=
  finite_group_of_structure h.structure_bound

end LogRank

