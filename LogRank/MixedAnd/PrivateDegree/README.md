# Privately selected low-degree functions

Import `LogRank.MixedAnd.PrivateDegree`. The declarations are in
`LogRank.PrivateDegree`. This development proves the deterministic
communication results in `lower/private-degree.md`. The related
[mixed group application](../MixedInput/README.md) also imports the
[signed formulation](Sign.lean).

## What the protocols compute

Let I be a finite set of coordinates, T(i) the alphabet at coordinate i,
and X,Y the finite private input types. The slice F(t,x,y) may depend in
an arbitrary way on both private inputs. Each fixed t admits a public
Boolean protocol of cost C. Each coordinate of the actual t = a(x,y)
admits a public [value protocol](../../RangeSpec.lean) of cost c. The
output is F(a(x,y),x,y). There is no independence assumption.

The definitions of block sensitivity, product degree, joint width and
cost are in [Spec](Spec.lean). Block sensitivity at most b means every
disjoint collection of sets on which changes can flip the output has
size at most b, at every point of the product. Degree at most d means
a finite sum of real functions each depending on at most d coordinates.
The definition uses the zero-one output. `sign_degree_iff` gives the
equivalent signed version.

Write L(n) for the ceiling of the base-two logarithm. The uniform bound
in bits is

    (2b+1) · (C + 2b³c + 6b²(u + 2C + 2)²).

| Theorem | Parameter u |
| --- | --- |
| [private_sensitive](Play.lean) | b L(1 + ∑ᵢ card T(i)) |
| [private_sensitive_actual](Actual.lean) | b (L(1 + card I) + c) |
| [private_sensitive_width](../PrivateDegree.lean) | L(1+D) + b L(1+2b³) |

D bounds the dimension of the real span of all public signed slices,
each viewed as one vector indexed by X × Y. Only the first row requires
finite ambient alphabets. For the other rows [Actual](Actual.lean)
restricts to the at most 2ᶜ attainable values at each coordinate.
[private_degree and private_degree_width](../PrivateDegree.lean) use
b = d². The [binary-switch proof](Degree.lean) observes that a summand
depending on d coordinates sees at most d independent switches. It
then applies the verified [Bernoulli derivative bound](../../MixedSampling/Bernoulli.lean).

## The hitting protocol

[Public](Public.lean) defines `Reveals` by an actual binary protocol
whose output satisfies a relation at every input in the specified
rectangle. A continuation may depend on the output and on the
transcript rectangle. In [Rank](Rank.lean), a real test is active at a
nonzero entry. It has a nonempty label set of size at most d. At each
input at most ℓ active tests can have pairwise disjoint label sets.

* [Tests.hitting](Hitting.lean) produces a set of at most 2ℓd² labels
  meeting every active test. If there are at most 2ᵘ tests of rank at
  most 2ᵛ and a pool of fewer than 2ʷ witness rectangles, its cost is
  6ℓ²(u+v+1)w. Each nonzero entry must have a witness in the pool that
  contains it and lies entirely in that test's nonzero set.
* [Tests.hitting_covers](Covers.lean) charges 6ℓ²(u+v+1)² when each test
  has a cover of size at most 2ᵛ, with no rank assumption. It replaces
  tests by individual rank-one rectangle indicators.
* [Tests.representatives](Representatives.lean) reduces the number of
  tests to at most D · min(binomial(p+d,d), (p+1)ᵈ) when their joint span
  has dimension D. Every hitting set of size at most p for this
  subfamily works on the entire family. [Selector](Selector.lean)
  encodes forbidden coordinates as roots of a polynomial. Grouping
  the terms of a product of d evaluations by multisets of powers gives
  the binomial factor. Repeated labels pad a nonempty label set.

At matching bound s, the rank of each s-fold product is charged to
every coordinate in its label union. [Heavy](Heavy.lean) selects
coordinates whose accumulated charge is at least 1/(2d) of the total
product rank. Every witness avoiding these coordinates forces at least
a quarter drop in the total on one of its projections. On failure by
both players the selected coordinates hit every active test. When the
total vanishes the matching bound decreases.

## Why 2b+1 rounds suffice

[Near](Near.lean) proves that a minimal sensitive change has size at most
b by considering the single-coordinate reversals at its endpoint.
[Compare](Compare.lean) uses differences of signed slices as the tests,
so their joint span is contained in the original slice span. A hitting
set for the minimal changes is a public baseline certificate.

A wrong baseline prediction makes the certificate itself sensitive at
the actual input. Restoring only the certificate positions to baseline
values forces the baseline output, since previously fixed positions
already agree. Future certificates use fresh coordinates. Consequently
at most b predictions can be wrong. [Certificate](Certificate.lean)
and [Play](Play.lean) implement this by maintaining one remaining
mistake budget for each possible true bit. This sharpens the draft's
2b²+1 rounds and also gives cost C when b = 0.
