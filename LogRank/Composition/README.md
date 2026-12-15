# Alternating and small composition factors

The [closed statements](../CompositionSpec.lean) model each nonabelian
simple composition factor as a simple quotient of a subnormal subgroup.
There is no condition on abelian factors. Alternating factors may have
arbitrary degree. Every remaining nonabelian factor has natural log order
at most B, for some B ≥ 1.

For r the real rank of the full sign multiplication matrix, the
[protocol](../Composition.lean) uses at most

    max(B^5668, exp(10^23 log(2r)^(2/3)))

bits. If every nonabelian factor is alternating, the second term suffices.
The bound also applies to separate arbitrary maps into the group, with
rank still measured on the entire multiplication matrix.

## Why the threshold is uniform

Set L = 1 + log(2r) and b = max(B, L^40). An alternating group of
degree at most six has log order at most 36, which is covered by L^40.
For every subgroup of index at most r the [low-index lemma](../RelativeNormalizer/Index.lean)
preserves the profile at b. This is why the block induction does not
charge a separate loss at every restriction.

The [relative normalizer bound](../RelativeNormalizer/README.md)
now applies at cost 10⁵ (1 + b + log r)⁵. [The parametrization](../Layers/README.md)
uses a larger cutoff on the number of letters, leaving the parameter
group with small simple sections. [Budget](Budget.lean) bounds the log
orders of these sections by max(B^26, L^40965). The exponent 218
in the [section theorem](../SectionSpec.lean) leads to 26 × 218 = 5668.

[Protocol](Protocol.lean) passes first to a faithful image of degree
at most the real rank. A quotient inherits the required composition
profile. Only the parameter group needs a bound on all simple sections.
[Cost](Cost.lean) absorbs the polynomial growth in degree and the
powers of L into the exponential term.

The constants record a uniform proof and have not been optimized.
