module

public import LogRank.PowersComm.Fixed
public import LogRank.PowersComm.Subpower

/-!
# Protocol bounds from tensor rank reduction

`Powers.power_bound` uses the cube-root theorem on terminal rectangles.
`Powers.fixed_power_bound` absorbs the exponential remainder into the
degree-dependent constant. The two hereditary results use only
rank reduction, direct communication and public rectangle iteration.
-/
