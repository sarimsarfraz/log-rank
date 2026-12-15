module
public import LogRank.ScaleBridge.Stein
public import LogRank.ScaleModel.Main

/-!
# The all-rank bound for total Boolean matrices

The two constants are uniform over the finite input types, the two
distinct real scalars encoding the outputs and the joint input law.
-/

@[expose] public section
noncomputable section
namespace LogRank

/-- The same changed law and coefficient matrix realize both Grams. -/
theorem joint_model : ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 1 ≤ C ∧ ScaleModel.Model α C := by
  obtain ⟨α,C,ha,hb,hc,h⟩ := ScalePass.schedule
  exact ⟨α,C,ha,hb,hc,ScaleModel.model h⟩

/-- Deterministic protocols and monochromatic rectangles under arbitrary
joint laws, for every finite total Boolean matrix. -/
theorem scale_bound : ScaleBound := by
  obtain ⟨_,_,ha,_,hc,h⟩ := joint_model
  exact ScaleBridge.scale_of_joint_model ha hc h

/-- A rank-only subpower bound with no structural restriction. -/
theorem general_subpower : GeneralSubpower := ScaleBridge.subpower scale_bound

end LogRank
