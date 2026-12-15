module
public import LogRank.TwoThirds.Inverse
public import LogRank.TwoThirds.Covers
public import LogRank.TwoThirds.Values

/-!
# Solvable multiplication matrices with exponent two thirds

The constant is uniform in the solvable group. The rank is the full
matrix rank, over the reals for signs. No bounded image size, derived
length, or exponent assumption is used.
-/
public section
namespace LogRank

theorem solvable_two_thirds : SolvableTwoThirds :=
  TwoThirds.solvable TwoThirds.inverse

theorem nilpotent_two_thirds : NilpotentTwoThirds :=
  TwoThirds.nilpotent TwoThirds.inverse

theorem solvable_coset_two_thirds : SolvableCosetTwoThirds :=
  TwoThirds.solvable_coset TwoThirds.inverse

theorem solvable_cover_two_thirds_on : SolvableCoverTwoThirdsOn :=
  TwoThirds.cover_on TwoThirds.inverse

theorem solvable_cover_two_thirds : SolvableCoverTwoThirds :=
  TwoThirds.cover TwoThirds.inverse

theorem solvable_complex_two_thirds : SolvableComplexTwoThirds :=
  TwoThirds.complex_range TwoThirds.inverse

theorem solvable_real_two_thirds : SolvableRealTwoThirds :=
  TwoThirds.real_range TwoThirds.inverse

end LogRank
