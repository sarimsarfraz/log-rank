module
public import LogRank.Difference.Degree

/-! Applying a purely group-theoretic condition to the composition factors. -/
public section
namespace LogRank
open Real

theorem differences_two_thirds {G : Type} [Group G] [Fintype G]
    (h : OnFactors G DifferenceAlternative) (f : G → Bool) :
    ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
      (k:ℝ) ≤ exp (10^23 * log (2*((productMatrix f).rank:ℝ))^(2/3:ℝ)) := by
  apply quadratic_factor_two_thirds G _ f
  intro H hh S _ _ hn p hp
  exact (h H hh S hn p hp).imp_right Difference.quadratic

theorem finite_group_of_differences (h : SimpleDifferenceBound) : FiniteGroupTwoThirds := by
  refine ⟨10^23,by norm_num,?_⟩
  intro G _ _ f
  apply differences_two_thirds _ f
  intro H _ S _ _ hn p hp
  have : Finite S := Finite.of_surjective p hp
  exact h S hn

end LogRank
