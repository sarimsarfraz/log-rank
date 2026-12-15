module
public import LogRank.Switching.Cost
public import LogRank.Switching.Runs
public import LogRank.Switching.Convex
public import LogRank.Switching.Schedule
public import LogRank.Switching.Graphs
public import LogRank.Switching.Lines
public import LogRank.Switching.Smooth

/-!
# Equivalent endpoint problems for the log-rank conjecture

These are equivalences. Neither side is assumed as a global axiom.
-/
@[expose] public section
namespace LogRank.Switching

theorem switching :
    (SignConjecture ↔ Conjecture) ∧
    (Conjecture ↔ CheapCylinders) ∧
    (Conjecture ↔ Polylog OnCylinders) ∧
    (Conjecture ↔ Polylog Restricted) ∧
    (Conjecture ↔ Polylog Scheduled) ∧
    (Conjecture ↔ Polylog OnCubic) ∧
    (Conjecture ↔ Polylog OnQuadrics) :=
  ⟨sign_iff,cheap_iff,cylinders_iff,restricted_iff,scheduled_iff,cubic_iff,quadrics_iff⟩

end LogRank.Switching
