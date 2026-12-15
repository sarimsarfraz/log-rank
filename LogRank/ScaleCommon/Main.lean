module
public import LogRank.ScaleCommon.Family
public import LogRank.ScaleCommon.Schedule

/-!
# One polynomial model for every pair of words in a finite family

The changes of law and coefficient choices precede both word indices.
The error is in rectangular nuclear norm, with the threshold uniform
in the number, lengths and dimensions of the fields.
-/

@[expose] public section
namespace LogRank.ScaleCommon
open ScaleModel

theorem MixedSchedule.common {α C : ℝ} (hs : MixedSchedule α C) : CommonModel α C := by
  intro n d K H δ hn hk hh hd hd' hcost X L _ _ V _ hl hv μ f hf
  have h := hs hn hk hh hd hd' hcost
  obtain ⟨ν,W,fw,P,hν,hP,hc⟩ := ScaleIteration.promise advance ScaleTerminal.terminal
    ScaleTerminal.small h μ (family n f) (family_valid hn hh hl hv hf)
  exact ⟨ν,W,fw,P,hν,hP,family_matches hc⟩

/-- The common moment theorem with the holomorphic pairing written in the
orthogonal monomial basis. It includes empty words and repeated labels. -/
theorem common_model : ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 1 ≤ C ∧ CommonModel α C := by
  obtain ⟨α,C,ha,ha',hc,hs⟩ := schedule
  exact ⟨α,C,ha,ha',hc,hs.common⟩

#print axioms family_matches
#print axioms common_model

end LogRank.ScaleCommon
