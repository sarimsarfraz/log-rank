# Uniform solvable-group bound with exponent two thirds

Read the [statements](../TwoThirdsSpec.lean) for the full hypotheses.
The final protocol theorem in [TwoThirds](../TwoThirds.lean) quantifies
over all finite solvable groups, including all finite nilpotent groups.

## Inverse step

For integer d ≥ 1 set D = 10¹¹ d and L = 10⁴ D². The application uses
10¹⁵ D² ≤ log K ≤ 10²⁰ D². The active distribution has at most K^d
atoms. If no subgroup of the prescribed index causes sufficient loss
of degree mass, [Robust](Robust.lean) allows a change in density by a
factor up to exp(L). The [character monoid](../CharacterMonoid/README.md)
then provides weak observation bounds, decoding and rare reducibility
of long products.

[Restriction](Restriction.lean) proves a lower bound exp(−20L) for the
sum of the norms of the irreducible two-letter coefficient bundles.
Its ingredients are [balanced laws](../Balance/README.md),
[retained lists](../BalanceBook/README.md),
[marked rows](../MarkedRows/README.md),
[local test recovery](../LocalRecord/README.md) and the
[polynomial comparison](../MarkedPoly/README.md).
[Inverse](Inverse.lean) uses the identity f² = 1 and bounds the discarded
reducible products separately. It concludes that the sum of the Fourier
block norms is at most K.

## Descent and protocols

For rank r > 0 set t = log(2r)^(1/3). [Scale](Scale.lean) uses
d = ⌊t / 10¹³⌋ and K = exp(2 · 10¹³ t²). The small-rank case is separate.
The threshold K^501 absorbs the subgroup and density costs.
[Descent](Descent.lean) finds a monochromatic left coset and gives
a deterministic binary protocol. [Covers](Covers.lean) handles private
maps and ordered products of subgroups. [Values](Values.lean) treats
finite output sets by interpolation. [Partial](Partial.lean) transfers
the bound to integer boxes and popular products with their own rank
parameters.

## Abelian and binary queries

[AbelianSpec](AbelianSpec.lean) states the corresponding worst-case
query bounds. [AbelianKernel](AbelianKernel.lean) and
[AbelianRound](AbelianRound.lean) use a constant coset to lower
the Fourier support. [AbelianTrees](AbelianTrees.lean) tracks the
answer lengths and specializes to binary parity. The closed corollaries
in [Abelian](Abelian.lean) also provide finite-alphabet protocols.
