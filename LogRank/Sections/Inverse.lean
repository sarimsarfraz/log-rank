module
public import LogRank.TwoThirds.Inverse
public import LogRank.SectionDescent.Spec

/-! Restriction principle with a bound only on nonabelian simple sections. -/
public section
namespace LogRank

theorem SectionDescent.inverse : SectionDescent.Inverse := by
  intro G A _ _ _ P f r d K hs hr hd hk hl hh hb ht
  let _ : Fact (Sections.Small G (K^7)) := ⟨hs⟩
  let D := 10^11*d
  have he : (D:ℝ) = 10^11 * (d:ℝ) := by unfold D; push_cast; norm_num
  rw [← he] at hl hh
  obtain ⟨n,L,h⟩ := TwoThirds.scale_exists hd (D := D) rfl hk hl
  rw [← Fintype.card_fin n] at h
  exact TwoThirds.from_sign h hh f hr hb ht

end LogRank
