module
public import LogRank.SectionGroups
public import LogRank.SectionDescent.Corollaries

/-! Extensions of the section estimate to finite alphabets and product covers. -/
public section
namespace LogRank

theorem section_cover_two_thirds_on : SectionCoverTwoThirdsOn :=
  SectionDescent.cover_on SectionDescent.inverse

theorem section_cover_two_thirds : SectionCoverTwoThirds :=
  SectionDescent.cover SectionDescent.inverse

theorem section_complex_two_thirds : SectionComplexTwoThirds :=
  SectionDescent.complex_range SectionDescent.inverse

theorem section_real_two_thirds : SectionRealTwoThirds :=
  SectionDescent.real_range SectionDescent.inverse

end LogRank
