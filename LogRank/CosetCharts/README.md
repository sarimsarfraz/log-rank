# Coset charts

[Spec](Spec.lean) states the direct-product and split-extension bounds.
[Protocol](Protocol.lean) proves both. The hypotheses concern each factor
separately. They impose no bound on the number of factors or tower steps.
No classification of finite simple groups is used.

Write r for the real rank of the sign multiplication matrix and c for a
nonnegative integer. A starting group has a subgroup M such that

* each nonabelian simple composition factor of M is alternating or has
  log order at most B
* for every nontrivial irreducible unitary action of the starting group
  of degree d ≤ r, the index of M is at most d^c.

An arbitrary tower of subgroup inclusions can follow. For each inclusion
H ≤ K in the tower, require

    [K:H] e^(c+1) ≤ d^(c+1)

whenever an irreducible representation of K of degree d ≤ r is nontrivial
and a constituent of its restriction to H has degree e. Constituents of
degree one are included. This is a substantive restriction even if the
index is small. For example, a restriction containing a constituent of
the same degree forces the index to be one. Normality is unnecessary.

## Accounting for the degree

[Basic](Basic.lean) defines a common surjection from a finite parameter
group with controlled composition factors. For each degree d ≤ r the aim
is that the entries of a unitary action after this surjection and all
their left translates lie in one space of dimension at most d^C.
[Cosets](Cosets.lean) takes C = c+2. A transversal is enumerated by a
cyclic group of order the index. In the starting group its cost is at
most d^c, and the action on M costs d². At a tower step the contribution
per embedded copy is at most

    [K:H] e^(c+2) ≤ e d^(c+1).

Summing e over copies gives d. The trivial action needs only constant
functions. This proves the same bound after each step.

[Product](Product.lean) handles arbitrary finite direct products by
splitting an action of G × H into H-types. For a type of degree e and
multiplicity b, the copies carry one degree b action of G. All their
matrix entries share the same space of multiplicity coefficients.
This costs at most b^C e^C for the type, including every copy.
The bound ∑ (be)^C ≤ (∑ be)^C = d^C proves that the exponent stays fixed.

## Communication

An extra subgroup T with controlled composition factors may be
multiplied onto a homomorphic image of the direct product. If these sets
multiply onto the target group, add two to C. There is no injectivity
or normality requirement on the image. This includes split extensions.

The active representation has degree at most r. Independent
parametrizations for the two private inputs give a multiplication matrix
of rank at most r^(2C) on a group with controlled composition factors.
The [composition theorem](../Composition/README.md) therefore gives

    max(B^5668, exp(10^23 (2C+1) log(2r)^(2/3)))

bits. The specification uses C = c+2 for direct products and C = c+4
with the additional subgroup. These criteria do not assert that every
finite simple group admits such a tower.

## Testing one suborbit

[OrbitalSpec](OrbitalSpec.lean) and [OrbitalProtocol](OrbitalProtocol.lean)
give a further criterion for a faithful primitive permutation action of
G on a finite set X. For distinct x and y, write M for the stabilizer
of x, Δ for the M-orbit of y, and Q for the image of M acting on Δ.
Either of the following is sufficient.

* The logarithm of |Δ|! is at most B.
* The group Q satisfies the composition bound at B, and
  10⁴ (1 + log |X|)² ≤ B.

The second option allows arbitrarily large alternating composition factors
in Q. Neither option tests any of the other suborbits.

To see why one orbit suffices, take a minimal subnormal subgroup U of M
violating the desired profile. [Obstruction](Obstruction.lean) shows that
U maps trivially in every profile-bounded image of every intermediate
subgroup between U and M. When U fixes g·x it is contained in the
two-point stabilizer of x and g·x. Conjugate that stabilizer by g⁻¹ and
map it to Q. The image has index at most |X| in Q. It therefore inherits
the profile from the [low-index bound](../RelativeNormalizer/Index.lean),
or directly by the factorial bound on its order. Thus U fixes g·y.
[Orbital](Orbital.lean) shows that this implication propagates to all
points by primitivity, contradicting faithfulness.

For one group the communication bound adds 2 ⌈log₂ |X|⌉ to the ordinary
composition bound and does not change the rank. For arbitrary direct
products use instead the polynomial index condition on each M. The same
cost with C = c+2 then holds, independently of the number of factors.
