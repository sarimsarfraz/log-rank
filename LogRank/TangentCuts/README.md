# Parameters for a spectral cut

[Main](Main.lean) proves `LogRank.TangentArity.Cut.cut_budget` in the
form [CutStatement](../TangentChoice/CutSpec.lean). It supplies all
parameters in [CutBudget](../TangentArity/Budget.lean) for 1 ≤ j ≤ 2p.

Let d be the mark dimension. [Frame](Frame.lean) uses the same
dimension exponent D = 16(2p+1)r for the product, low spectral and
pencil bounds. Put P = S^p, δ = 1/P^1000 and X = P^(10000 exponent(D)).
[Scale](Scale.lean) shows P^10000 ≤ X ≤ k^(1/100000) and verifies the
strict bound for the state comparison.

* [Error](Error.lean) uses c = d/(X^5 d^j), row bound d^j P²/d and
  t = X^10/d. The first low spectral error term simplifies to P^4/X^5.
  The second is no larger. The j = 1 estimate follows separately.
* [Rooms](Rooms.lean) checks all logarithmic thresholds and bounds
  the multiplier by S/10.
* [Gram](Gram.lean) uses moment order ⌈S³⌉ for the Gram error.
* [Dimension](Dimension.lean) verifies the two tensor dimensions and
  combines the estimates into the parameter structures.
