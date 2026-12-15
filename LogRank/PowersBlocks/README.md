# Tensor rank from repeated tests

[RankReduction](../PowersSpec.lean) is a dichotomy for every finite
matrix with entries in {−1, 0, 1} and every probability law on its rows.
Write R for real rank, U for log K and d for log R / U. Assume
1000 ≤ U ≤ log R and 2 ≤ m ≤ exp(U/128). There is either

* a set of rows of probability at least exp(−100 K log R) whose
  restriction has rank at most R/2, or
* simultaneous bounds on L = m log R − log rank of the m-fold row
  powers. We have min(L, U/8) ≤ 100 m d log(2m) and
  L ≤ 10⁶ m d² log(2m).

The proof does not need a lower bound on K in terms of log R. See the
[regularization](../PowersRegular/README.md),
[rank transfer](../PowersRank/README.md) and
[entropy lemmas](../PowersEntropy/README.md).

## Proof map

1. [Telescoping](Telescoping.lean) and [Split](Split.lean) compare
   testing copies of a single pure state with independent draws. A
   dyadic sum through a suitable power of two charges a divergence
   at one scale to the entropy gained over the full interval.
2. [Short](Short.lean) uses a support test to prove the truncated
   estimate. [ShortRank](ShortRank.lean) transfers it to R. When U is
   large enough compared to m d log(2m), the truncation is inactive.
3. For the remaining range, group eigenvalues of the state on m−1
   copies by the ceiling of the log of dimension times eigenvalue.
   The lowest [bucket](Bucket.lean) includes the zero eigenspace.
   Pinch the m-copy state against the resulting projections on the
   last m−1 copies.
4. [Bessel](Bessel.lean) and [TraceWeights](TraceWeights.lean) bound
   the overlap between the original and compressed eigenspaces.
   [Pinching](Pinching.lean) and [Compression](Compression.lean) give
   entropy loss at most the logarithm of the number of buckets.
   These finite sums allow singular states throughout.
5. [Marginal](Marginal.lean) bounds the eigenvalues of each block.
   [Likelihood](Likelihood.lean) groups the clipped log ratios into
   integer levels. [Trace](Trace.lean) gives a partial-trace bound for
   each level, with exponential decay in the level. The [experiment](Experiment.lean)
   forgets the first bucket after the second measurement.
6. [Geometric](Geometric.lean) uses exponential weights to bound the
   mean level from the divergence in the split test. [Cost](Cost.lean)
   and [Long](Long.lean) sum the entropy deficits. The number of
   buckets costs O(d² log(2m)) per step in this remaining range.

[The assembly](../PowersBlocks.lean) combines the two bounds. The
[protocol recursion](../PowersPeel/README.md) may change the side of
the split at each node.
