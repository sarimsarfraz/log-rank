# Universal loss under additive noise

Import `LogRank.ParkWalk.Small`. In a finite binary vector space,
let X and W be independent, 0 < λ < 1 and m = 2ⁿ. All entropies use nats.
[Park.contraction](Main.lean) first chooses a subgroup U with
λ log |U| ≤ 2m H(X). For that same U and **every** noise law W,

$$
 H(X\mid X+W)
 \le \frac{149\log m}{2\log(1/\lambda)}H(X)
      +\frac{H(W)}m + H(W\mid W\bmod U).
$$

The estimate includes m = 1 and deterministic inputs.

* [Common](Common.lean) minimizes λ log |U| plus the sum of quotient
  entropies at lengths 1, 2, …, 2ⁿ taken in powers of two. Comparing
  with any further quotient controls each entropy loss separately.
* [Doubling](Doubling.lean) uses [rigidity](../ParkSamples/README.md)
  at each scale. It accumulates an additive bound on the entropy
  deficit. This works even when the final upper bound exceeds H(X).
  Diminishing increments then bound the information in one noisy sum.
* [Main](Main.lean) passes back to the original group. The cost for this
  step is the hidden entropy of W. [Smooth](../Park/Smooth.lean) proves
  the projection inequality using independent uniform noise.

## A choice for the dyadic application

Suppose L ≥ 1000, H(W) ≤ L²⁹, and every U of dimension at most L^100100
hides at most L⁻¹¹ entropy of W. Choose λ = L^−100000 and
L⁴⁰ ≤ m ≤ 2L⁴⁰. The [scale estimates](Scales.lean) and
[Park.one_small](Small.lean) give H(X | X+W) ≤ H(X)/32 + 2/L¹¹.
When H(X) ≥ 32 H(W), the inequality follows directly from H(W).
Otherwise the size bound puts U in the tested range.

Apply these hypotheses to a walk of T ≥ 1 independent copies of Y.
All shorter walks inherit both estimates. [Park.two_small](Small.lean)
uses the [posterior resampling argument](../ParkTwo/README.md) to give

$$
 H(X\mid X+Y,X+Z)\le \frac{32}{15}
 \left(\frac{2}{L^{11}}+\frac{H(X)}T\right)
$$

for independent X, Y, Z with Y and Z identically distributed.
