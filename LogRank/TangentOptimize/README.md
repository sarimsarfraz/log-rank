# Pointwise optimization and transport of tests

Import `LogRank.TangentOptimize.Main` for `LogRank.TangentOptimize.optimize`. It supplies one positive exponent for the two statements `Optimize` and `Prepare` in `Spec`. The former takes a pointwise product fit and an external covariance bound on every permitted change of law. It selects a regular field with variance at least 1/400 and a transport route. The latter simultaneously prepares a family of transported tests before the tangent is chosen. The dimension bound on the route's variable space is $K^{4D}$. The tests use the physical dimension bound $K^{5D}$.

## Selection

`Slots`, `Blocks`, `Freeze` and `Final` use one fixed register containing both sets of variables for every group, including empty groups. When a group is frozen its linear term uses the chosen center. Its unused first coordinate can stay in the variable penalty. The external covariance assumption rules out freezing the last group.

`Objective`, `Maximum`, `Slope` and `FirstVariation` give a global maximum and compute the derivative along every coordinate. `Denominator` and `Selected` turn a common distance bin into a bound on the first variation error. `Bins` uses intervals of width $\beta\rho^2$ in squared distance and bounds the number of intervals by $1+(2HR)^2/\beta$. `Gain` shows that low variance permits recentering on a restriction of mass at least one half. The guaranteed improvement is $1/(4H^2)$. `Progress` and `Iterate` use the resulting limit of $\lceil4H^2\rceil+J$ trials. `Tariff`, `Charges`, `Resources` and `Prices` include the restriction costs and losses in the explicit size threshold.

## Transport

For a selected point, write $T=P/(2w)$ and let $J_x$ denote the Jacobian of the current fit. `Normal` uses the positive definite matrix
$S_x=I+4T^*T+H^2J_x^*J_x$.
The route's auxiliary map is $S_x^{-1}H^2T^*$ and the map back to the old target is its composition with $J_x$. Both have norm at most $H^2$, independently of $w$. `Identity` derives the exact pairing identity. `Weak`, `Product`, `Loss` and `Valid` use the tangent estimates to bound its error. The leading term only needs the bound on the active nonlinear blocks. All maps are fixed before any later change of law or tangent.

## Preparation

`Certificate.start`, `Certificate.fixed`, `Certificate.restrict` and `Certificate.mono` support chains from the normalized identity. `Realizes` and `Models` compose programs on separate tensor registers. `Relax`, `Series` and `Inverse` approximate the inverse by a finite iteration with step $R^{-18}$. The contraction estimate holds on the full program space. `Certified` proves that the two exact transport maps preserve certificates.

`Column` gives the normalized identity as an admissible column. `List` regularizes all the programs and product tests together. `Approximate` applies the programmed rotation theorem to each approximation, and `Prepare` uses one simultaneous Markov restriction and the triangle inequality to obtain pointwise control for the original exact tests.

## Local verification

The targeted build is `lake build LogRank.TangentOptimize.Main`. An independent consumer checked the public statement and the three standard dependencies of the theorem, `propext`, `Classical.choice` and `Quot.sound`. The local declaration audit visited 897 declarations across the 62 optimizer modules, including 600 theorems and generated proof declarations.
