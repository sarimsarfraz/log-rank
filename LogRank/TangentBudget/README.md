# A schedule for tangent blocks

[Spec](Spec.lean) gives the numerical hypotheses `Checks` for a plan p.
[Main](Main.lean) proves `choices` for arbitrary fixed comparison
coefficients C₀,C ≥ 1 and arbitrary natural exponents L₀,L,B,U,J. Some
natural N then suffices for every K ≥ 2 and integer D ≥ 2 with
log K ≥ (2+D)^N. This N is the threshold exponent. The field `p.N`
counts blocks, and `p.T` counts trials in each block.

## Precision and dimensions

[Threshold](Threshold.lean) uses a filter whose eventual properties are
exactly those holding above some such uniform threshold. It verifies
that every fixed power of 2+D+log(2+log K) is eventually at most log K.
[Growth](Growth.lean) supplies closure under sums, products, rounding
and powers. In particular, a positive factor with polynomial logarithm
is eventually ≤ K^σ when the reciprocal of σ is polynomial.

[Design](Design.lean) specifies all parameters. [Base](Base.lean) and
[Factors](Factors.lean) prove the required size estimates. In order of
choice, the gain fixes the metric scale and the squared step per block h.
The block count is the ceiling of the cube of 64+n+log h+2 log G. This
choice [forces doubling to pass 2H](Doubling.lean), accounting for
tr Θ ≤ 4. The coefficient ceiling H then determines the precision and
trial count. [Trials](Trials.lean) proves the rank bound uniformly over
all tangent degrees and returned tolerances in the search range.

## Recurrences

For prefix l and grade j, set u = h/T and d = u G². A direct envelope
for the squared coefficient is 4(1+ld)^j. Raising the base by d increases
the power of degree j+1 by at least d times the previous power of degree j.
For the projected error use the same envelope with d = u C₃ and replace
4 by l times the one-step error. [Curve](Curve.lean) proves both
inequalities. [Endpoint](Endpoint.lean) checks the final prefix.
[Bounds](Bounds.lean) supplies the one-step results, the sum of the
energies and the sum of their square roots at every earlier prefix.

## Law changes

[Margins](Margins.lean) defines `p.Window j r` for a block starting
at rate r after j completed blocks. `p.window_zero` starts at 0.19.
`Checks.window_lower` gives r ≥ 0.12 and `Checks.window_next` permits
the next rate a−18σ. The per-trial cost `p.toll K` includes both
regularization and restriction. `Checks.trial_cost`, `Checks.test_cost`
and `Checks.block_cost` control every prefix, the next regularization
and the whole block respectively.

[Bridge](Bridge.lean) regularizes a unit coordinate field and restricts
a fixed linear image y to the unit ball. An average squared norm at most
one quarter pays for this restriction. Scalar and linear concentration
bound the change of variance by testing the squared distance from the
new mean. This preserves variance at least δ² and gives scalar and
linear rate r−σ. The sharper `Checks.restrict_image` uses no further
bound on the input field.
