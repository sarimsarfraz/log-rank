module
public import LogRank.Interaction.Orbit.Joint
public import LogRank.Interaction.Orbit.Conjugation
public import LogRank.Interaction.Orbit.DualDetect

/-!
# Detecting interactions by small invariant subgroups

All logarithms are natural. The stationary estimate is
'LogRank.Interaction.orbit_cost'. For two orbits, a single transport
witness bounds the cost via 'Transport.cross_cost'. The subgroup from
'transport_detector' or 'dual_detector' is independent of the witness,
including the particular marginal laws.

The proof uses a uniform right translate to couple alternatives.
A submodularity argument handles all possible alternative displacements
simultaneously. This avoids both a union bound over the orbit and any
loss depending on the size of the first orbit.
-/
