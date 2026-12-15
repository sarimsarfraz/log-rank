# Disjoint unions of negative gates

Import `LogRank.MixedAnd.Gates`. All results here are in the namespace
`LogRank.Gates`. [Query](Spec.lean) represents a deterministic binary
decision tree. Its cost counts ordinary queries to single input bits.

For width w ≥ 1, suppose each gate is the complement of a disjoint DNF
of width at most w. Suppose the positive supports of these gates are
pairwise disjoint on the full Boolean cube. Write f for their union.

* [NegativeGates.proposition](../Gates.lean) proves the depth bound
  (5w−2)w from `lower/disjoint-negative-gates.md`.
* `NegativeGates.query` strengthens this to (2w−1)w.
  `NegativeGates.query_degree` gives (2w−1)d whenever f has product
  degree at most d. [NegativeGates.degree](Degree.lean) gives d = w.
* [Layers.query_degree](Layers.lean) permits any number of negations
  and n disjoint OR layers above disjoint DNF leaves. Its depth bound
  is wd when n = 0, and 3^(n−1)(2w−1)d when n ≥ 1. Layers are counted
  uniformly along paths. A unary disjoint union can pad a short path.
  Taking d = w gives a quadratic bound at each fixed depth.

These bounds concern the displayed width. The degree might decrease
through cancellations. The result gives no lower bound for a lifted
communication problem.

## One-sided fractional block sensitivity

[Packing](Spec.lean) gives each sensitive block a nonnegative real
weight, with total weight through each coordinate at most one. The
indexing allows repeated blocks. This makes shrinking a family of blocks
possible without a separate merging argument.

[DisjointOr.negative](Disjoint.lean) and `DisjointOr.positive` give the
following bounds for arbitrary gates with disjoint positive supports.

| Common child bounds | Negative input | Positive input |
| --- | ---: | ---: |
| Negative B₀ and positive B₁ | B₀ + 2B₁ | B₁ |
| [Width-w disjoint DNF](Terms.lean) | 2w−1 | w |
| [Disjoint union of holes](Terms.lean) | 5w−2 | 2w−1 |

At a zero input each sensitive block activates a unique child. Two
distinct children cannot both survive flipping the union of two such
blocks. [Weighted pair counting](Orientation.lean) charges each pair
to a common label or to a child that does not survive. The latter
charge uses only coordinates outside the first block. For a DNF leaf,
a term that just became true has at most w−1 fresh coordinates. This
gives the sharper bound 1 + 2(w−1) for a disjoint DNF.

## The one-color decision tree argument

[Expansion.pivot](Pivot.lean) takes a nonconstant sum of terms on at
most d coordinates each. A nonzero coordinate difference is a sum of
terms on at most d−1 coordinates each. Induction gives a set of at
most d coordinates that is sensitive at every point. [Restriction](Restriction.lean)
applies this fact to the remaining free coordinates after each batch
of queries.

[query_one_side](Query.lean) needs a bound b on the number of disjoint
sensitive blocks at inputs of just one chosen color. Every nonconstant
restriction has a completion of that color. Querying a pivot uses up
one disjoint block at each such completion. After b rounds every
restriction is constant, giving depth bd. Unit weights turn a fractional
bound into this integral hypothesis. Choosing the positive color gives
the improvement for disjoint unions of holes.
