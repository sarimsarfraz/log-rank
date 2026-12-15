# Transfer at nearly linear precision

[transfer](Transfer.lean) produces constants c, C, L for both statements
in [Spec](Spec.lean). Fix a finite law, real data, a real tensor map of
operator norm at most R and a pointwise signal of size τ on the support.
The theorem fixes a **single real vector** for the second input. The
success probability is strictly greater than exp(−K^(e/3)). The output
tests may vary with the label.

* In the product version both input and output have finite gauges.
  The conclusion allows complex product tests of the complexified map.
  The retained signal is strictly greater than
  τ (τ/R)^ξ exp(−C(D+1)(1+1/ξ)/e).
* In the ordinary Hilbert version the threshold is τ exp(−C(D+1)/e).
  There is no power of τ/R in this factor.

The logarithm of K is required to exceed a fixed polynomial in the
size and precision parameters specified in each statement. The constants
are chosen before the finite types, law, operator and fields. The more
general complex-input variant in the manuscript is outside these statements.

## Proof map

1. [Regularization](Regularization.lean) packs the mean, scalar and mixed
   tests into one finite problem. The cost bounds the density pointwise.
   [The information comparison](Comparison.lean) keeps the same label
   across copies in each register.
2. [Gauge powers](Dual.lean) and the [filtered test](GaugeRun.lean)
   use a [first crossing](Crossing.lean). [Projection to product
   directions](Slots.lean) controls the loss on the pure factors.
3. [Packing](../ScaleSample/Packing.lean) bounds the logarithm of a
   separated set. [Finite sampling](../ScaleSample/Finite.lean) allows
   a common tuple to control many tests. [Scores](Sampling.lean) use
   this uniform conclusion before choosing the list.
4. [The bundle principle](../ScaleBundle/Principle.lean) fixes a violating
   tuple using the actual second marginal. [Selection](Selection.lean)
   uses a [decreasing potential](Drop.lean) and charges the tests added
   in each round.
5. [Price selection](Price.lean), [division](Division.lean) and
   [the independent experiment](Independent.lean) give the
   [escape estimate](Selected.lean). Division is a finite algebraic
   argument. The common [parameter choice](../ScaleSample/Parameters.lean)
   and the two specializations yield the public theorem.

[The combined model estimates](../ScalePrice/README.md) use both
versions. The proof of this transfer theorem has no joint model
hypothesis.
