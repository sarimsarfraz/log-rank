module
public import LogRank.ScalePrice.Main
public import LogRank.ScaleTransfer.Transfer

/-! Simultaneously valid constants for the five dimension-reduction estimates. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer

theorem all_estimates : ∃ (α C : ℝ) (L : ℕ), Estimates α C L := by
  obtain ⟨c,hc,_,A,hA,L,hp,hl⟩ := transfer
  exact ScalePrice.estimates hp hc (zero_le_one.trans hA) hl (zero_le_one.trans hA)

theorem extract : ∃ (α C : ℝ) (L : ℕ),
    0 < α ∧ gaugeRate α ≤ base/100 ∧ 1 ≤ C ∧ 1 ≤ L ∧ Extract α C L := by
  obtain ⟨α,C,L,ha,hg,hC,hL,he,_⟩ := all_estimates
  exact ⟨α,C,L,ha,hg,hC,hL,he⟩

end LogRank.ScaleCuts
