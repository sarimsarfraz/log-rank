# Ordered sums with few partial sums

Alice knows x and Bob knows y. For public functions s₀,…,sₘ with s₀ = 0,
assume Bob can learn sᵢ₊₁ − sᵢ in c bits for each i. On each pair (x,y),
suppose the path visits at most k distinct values. The set of values may
depend on both inputs. For d = ⌈log₂(2+m)⌉ + c, two upper bounds in bits
for learning sₘ are

* (8192 d³)^(k−1), by [explicit](../Ordered.lean),
* (8192 d²)^(k−1) (k−1)! d, by [improved_sums](Refined.lean).

For 2 ≤ k ≤ d+1 the second bound is at least as good as the first.
For fixed k ≥ 2 its exponent in d is 2k−1. Natural subtraction truncates
at zero. With k = 1 the endpoint is known without any communication.
Both bounds work in an arbitrary real vector space. For a Boolean result,
Bob can announce it to Alice in one more bit.

The [scalar specification](../OrderedSpec.lean) defines private outputs
at leaves of a binary protocol and [the vector version](../OrderedVector/Spec.lean)
defines the path hypotheses. There is no bound on the input sizes or
on the number of possible answers as y varies.

## How the proof works

1. A protocol bit splits a rectangle of inputs. At a leaf the output is
   a function of y. Consequently a scalar c-bit step has rank ≤ 2ᶜ,
   and every interval displacement has rank ≤ 2ᵈ. See
   [Factors](Factors.lean) and [Projected](Projected.lean).
2. A test on k path positions is witnessed by the nonvanishing of a
   determinant of products of affine functionals. [Common](Common.lean)
   chooses one set of probes simultaneously for every relevant tuple.
   [Distinct](Distinct.lean) supplies this test for distinct points.
   [Detector](Detector.lean) sums squares of determinants to obtain a
   nonnegative matrix supported exactly where some k-tuple exists.
3. For a failure event of rank ≤ R and density at most 1/(4R),
   [Clear](Clear.lean) finds a failure-free rectangle of relative area
   at least 1/4. [Peeling](Peeling.lean) bounds the remaining mass
   linearly in the failure probability. This controls accumulated
   losses under repeated bisection.
4. A [marker](Rules.lean) gives Bob the relative positions of a successful
   tuple. [Pair](Pair.lean) finds two points via a nonzero step.
   [Bisection](Bisection.lean) treats k ≥ 3. When neither half admits a
   successful tuple, the lower-order protocol recovers relative positions
   in each half. Taking a successful leaf of a protocol costs only its
   depth in the logarithm of the reciprocal area, by [Extract](Extract.lean).
5. [Heights](Heights.lean) aligns any two full markers. Both enumerate
   the same heights on each input, so subtracting their vector sums gives
   k times the difference of the anchors. [Known](Known.lean) moves
   toward each endpoint. [Rectangles](Rectangles.lean) deduces a
   column-constant subrectangle inside every product subdomain.
6. [BobRank](../BobRank/Main.lean) turns hereditary relative area ≥ 2⁻ᵃ
   and rank ≤ 2ᵈ into a protocol of cost 102 d (a+d). A linear functional
   separating the finitely many relevant answers transfers the scalar
   conversion to vector outputs. [Induction](Induction.lean) isolates
   the recurrence. In [Refined](Refined.lean) the k lower-order calls
   are charged at their actual number, saving one power of d per step
   after the first.

## Consequences and scope

[Applications](Applications.lean) covers integer-weighted rectangles
when every partial sum lies in an input-dependent interval of width k,
and private lists of weighted predicates from a common dictionary.
[Geometry](Geometry.lean) gives the second bound for the
[algebraic variants](../OrderedAlgebraic/README.md). There are also
[cospherical paths](../OrderedSphere/README.md) and
[paths on strictly convex graphs](../Switching/Convex.lean).

[EquivalenceSpec](EquivalenceSpec.lean) states the two unrestricted
conjectures using 0,1 rank. [Partition](Partition.lean) constructs a
disjoint cover of the true entries by at most 2ⁿ rectangles from an
n-bit protocol. The corresponding path uses two heights and one bit
per step. [Equivalence](Equivalence.lean) proves the converse at
polylogarithmic cost and also covers ordinary real rank
of the specified ±1 entries. Constructing these paths at
the required cost for arbitrary matrices remains open.
