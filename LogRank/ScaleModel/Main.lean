module

public import LogRank.ScaleModel.GapTest
public import LogRank.ScaleAdvance.Stein
public import LogRank.ScaleAdvance.Main
public import LogRank.ScaleIteration.Main
public import LogRank.ScaleTerminal.Main

/-!
# Common polynomial model for a field and its tensor square

The discrepancy estimate at each distinguished input gives the paired
recurrence. The affine comparison then uses one covariance for all later
changes of law. The resulting dimension step, iterated with the numerical
schedule, gives the two Gram approximations with one coefficient matrix.
-/

@[expose] public section
namespace LogRank.ScaleModel

theorem prepared_stein : ScaleAdvance.PreparedStein :=
  ScaleAdvance.stein_of_gap @gap_test

theorem scenarioComparison : ScenarioComparison :=
  ScaleAdvance.comparison_of_stein prepared_stein

theorem advance : Advance :=
  ScaleAdvance.advance scenarioComparison

/-- The schedule suffices for both nuclear-norm estimates at the same law. -/
theorem model {α C : ℝ} (h : Schedule replacementCheck α C) : Model α C :=
  ScaleIteration.model h advance ScaleTerminal.terminal ScaleTerminal.small

#print axioms prepared_stein
#print axioms scenarioComparison
#print axioms advance
#print axioms model

end LogRank.ScaleModel
