# Separable acceptance on symmetric extensions

Import `LogRank.PPTWedge.Rejection` for all results below. The namespace is
`LogRank.PPT.Wedge`. The [main example](Main.lean) imports just the
components it needs.

The [specification](Spec.lean) uses finite complex matrices and
[states](../PPTSpec.lean). `SepPositive M` means an **exact finite sum**
of tensor products of positive semidefinite matrices. In all the examples
both M and I − M are positive. A product input may consist of arbitrary
mixed local states. The extended input is a unit vector, with no condition
on partial transposes of the input state. The ordered pair map `pair`
splits out two distinct sites. `Perfect` uses [partial trace](../PPTSites/Reduction.lean)
on the remaining sites.

## Statements

| Theorem | Assumptions and conclusion |
| --- | --- |
| [`counterexample`](Main.lean) | For k ≥ 2, local dimension binom(4k, 4). Every ordered pair scores 1 on a symmetric extension. Every product scores at most 2/3. |
| [`two_sided`](TwoSided.lean) | Two groups of k sites with independent permutations, local dimension binom(8k, 4). Every pair across the two groups scores 1. Product scores are at most 2/3. |
| [`one_sided`](Asymmetric.lean) | One A and k interchangeable B sites, of dimensions binom(2k + 3, 3) and binom(2k + 3, 2). Every A,B marginal scores 1. The product optimum equals 2/3, attained by local basis vectors. |
| [`hSep_paired`](AmplifyMax.lean) | If M is a finite sum of positive products and N is positive, the optimal product score for [`PPT.paired M N`](../PPTMessage/Repeat.lean) equals the product of their optimal scores. No upper bound by I is needed. |
| [`amplified`](AmplifyPower.lean) | For k ≥ 2 and n ≥ 1 copies grouped by site, local dimension binom(4k, 4)ⁿ, perfect acceptance, and product score at most (2/3)ⁿ. |
| [`amplification`](Amplify.lean) | With n = ⌈log k⌉ the product bound tends to 0, and the natural log of the local dimension is at most 36(log k)² for every k ≥ 2. |
| [`no_logarithmic_bound`](Negative.lean) | For each real C and all sufficiently large k, a single separable accepting effect separates every A,B marginal from the entire separable hull by strictly more than C √(log(dim A)/k). |
| [`rejection`](Rejection.lean) | For k ≥ 2 the one-sided construction preserves positivity of acceptance under partial transpose. Positivity fails for the transposed rejection effect. Thus it fails `PPT.Measurement`. |

The two variants quantify over all natural k. Claims about selected sites
are vacuous for k = 0. The product supremum `hSep` is a maximum on nonempty
spaces by compactness. The convention for an empty space is 0.

## Proof details

[Order](Order.lean) and [Basis](Basis.lean) index exterior basis vectors by
subsets of a fixed size. Each subset has an arbitrary chosen enumeration.
Summing over its permutations with their signs and dividing by the square
root of their count gives an isometry. In the global [volume form](Orientation.lean),
permuting blocks of even size preserves the sign. [Expand](Expand.lean)
and [Four](Four.lean) expand two selected coordinates. Exchanging the
first two letters of each group acts by two transpositions. The analogous
calculation for a triple and a pair is in [AsymPerfect](AsymPerfect.lean).

[Swap](Swap.lean) compresses the even projector of the exchange. For
separability, [Phases](Phases.lean) averages independent, uniformly
distributed fourth roots of unity. Rotating one coordinate kills every
unbalanced fourth moment. The two balanced pairings coincide on the
diagonal, so [Separate](Separate.lean) adds one positive diagonal sum
there. This gives a finite decomposition before local compression.

[Cyclic](Cyclic.lean) and [Triple](Triple.lean) prove the one-third
occupation bound using Cauchy–Schwarz on three orthogonal cyclic translates.
[Operator](Operator.lean) dualizes the bound. [Marginal](Marginal.lean)
sums it over the columns of a density factor and all trailing indices.
The [swap identity](Score.lean) gives (1 + 1/3)/2 = 2/3.
[AsymOverlap](AsymOverlap.lean) verifies the exact squared overlap 1/3
for a basis pair contained in a basis triple.

For multiplication, [AmplifyCondition](AmplifyCondition.lean) keeps
conditional matrices unnormalized, so zero-probability outcomes contribute
zero. [AmplifyBound](AmplifyBound.lean) gives the upper bound even when
a party entangles its own copies. Tensor products of maximizers give the
lower bound. [AmplifyProduct](AmplifyProduct.lean) identifies the two-site
reductions after grouping.

Finally, [Transpose](Transpose.lean) expresses the transposed accepting
effect as (I + YYᴴ)/2. Positive transposed rejection would force every
column of Y to have squared norm at most 1. For d = 2k + 3, the
[overlap count](KernelMass.lean) gives total squared norm at least
binom(d, 3)/3, strictly more than the d columns when d ≥ 7. This argument
is independent of the positive approximation theorems.
