module
public import LogRank.TangentRun.Grouping
public import LogRank.TangentCoarse.Main
public import LogRank.TangentAudit.Main

/-!
# Deterministic communication for unrestricted Boolean matrices

A single pair of constants works for all finite rectangular matrices,
all injective real encodings of the two entries and every joint law.
-/
@[expose] public section
namespace LogRank

theorem tangent_bound : TangentBound :=
  TangentRun.conditional TangentCoarse.search

theorem tangent_literal : TangentAudit.Literal :=
  TangentAudit.literal tangent_bound

theorem tangent_zero_one : TangentAudit.ZeroOne :=
  TangentAudit.restrict tangent_literal

end LogRank
