module
public import LogRank.SectionSpec
public import LogRank.Sections.Inverse
public import LogRank.SectionDescent.Bounds

/-! Unconditional proofs of the two section bounds. -/
public section
namespace LogRank

theorem section_two_thirds : SectionTwoThirds := by
  intro G _ _ B hb hs
  exact SectionDescent.protocol SectionDescent.inverse hs hb

theorem section_coset_two_thirds : SectionCosetTwoThirds := by
  intro G _ _ B hb hs
  exact SectionDescent.coset SectionDescent.inverse hs hb

end LogRank
