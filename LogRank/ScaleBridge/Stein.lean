module
public import LogRank.ScaleBridge.Algebra
public import LogRank.ScalePass.Main
public import LogRank.ScaleIteration.Main
public import LogRank.ScaleTerminal.Main
public import LogRank.ScaleAdvance.Main
public import LogRank.ScaleAdvance.Comp

/-! Assembly through the one remaining identity about mixed moments. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBridge

open ScaleModel ScaleAdvance

/-- A Stein estimate on the prepared support suffices. All scalar
constraints are discharged by the uniform schedule. -/
theorem model_of_stein (hs : PreparedStein) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 1 ≤ C ∧ Model α C := by
  obtain ⟨α,C,ha,hb,hc,h⟩ := ScalePass.schedule
  exact ⟨α,C,ha,hb,hc,ScaleIteration.model h (advance (comparison_of_stein hs))
    ScaleTerminal.terminal ScaleTerminal.small⟩

theorem scale_of_stein (hs : PreparedStein) : ScaleBound := by
  obtain ⟨_,_,ha,_,hc,h⟩ := model_of_stein hs
  exact scale_of_joint_model ha hc h

theorem subpower_of_stein (hs : PreparedStein) : GeneralSubpower :=
  subpower (scale_of_stein hs)

end LogRank.ScaleBridge
