module
public import LogRank.InverseProduct.Bare
public import LogRank.InverseProduct.Orbit
public import LogRank.InverseProduct.Families
public import LogRank.MixedAnd.Main

/-! Communication bounds for full products in finite inverse semigroups. -/
@[expose] public section
noncomputable section
namespace LogRank
open Finset
open scoped Classical Pointwise


open InverseProduct

theorem inverse_points : PointReduction := point_reduction MixedAnd.mixed

theorem inverse_encoded : EncodedReduction := encoded_of_point inverse_points

theorem inverse_bare : BareReduction := bare_reduction inverse_encoded

theorem inverse_reduction : Reduction := reduction MixedAnd.mixed

theorem inverse_orbits : OrbitReduction := orbit_reduction inverse_points

theorem inverse_central : CentralReduction := central_reduction inverse_orbits

theorem inverse_bounded : Bounded := bounded MixedAnd.mixed

theorem inverse_aperiodic : Aperiodic := aperiodic MixedAnd.mixed

theorem inverse_bare_aperiodic : BareAperiodic := bare_aperiodic inverse_aperiodic

theorem inverse_polylog : InversePolylog ↔ GroupPolylog := polylog_equivalence MixedAnd.mixed

theorem inverse_bare_polylog : BarePolylog ↔ GroupPolylog :=
  bare_iff_polylog.trans inverse_polylog

theorem inverse_two_thirds : Stretched ↔ FiniteGroupTwoThirds :=
  stretched_equivalence MixedAnd.mixed

theorem inverse_bare_two_thirds : BareStretched ↔ FiniteGroupTwoThirds :=
  bare_iff_stretched.trans inverse_two_thirds

theorem inverse_solvable : SolvableMaximal := solvable_maximal inverse_reduction

theorem inverse_structural : StructuralMaximal := structural_maximal inverse_reduction

theorem inverse_concrete : ConcreteMaximal := concrete_maximal inverse_reduction

theorem inverse_of_classification (h : ConcreteClassification) : BareStretched :=
  bare_iff_stretched.mpr (stretched_of_classification inverse_reduction h)

end LogRank
