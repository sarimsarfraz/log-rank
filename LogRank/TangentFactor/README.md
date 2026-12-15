# Selecting a small first factor

[Main](Main.lean) proves `LogRank.TangentArity.small_of_inverse` for
the two statements in [TangentArity.Spec](../TangentArity/Spec.lean).
The input inverse theorem gives a product witness on an event of
probability at least exp(−K^(e/5)). The output has two factors and a
law with log density increase at most K^(3e). The first-factor
second-moment inequality holds on the **original** law with exactly
the original constant K^(−e/10⁵).

Let u be the input dimension and j the number of factors. Write
w = 1/m^(j^A) and r = u^(1/j) m^(j^(A+4)). The output dimensions are
at most r and ur. The pointwise signed overlap under the new law is
at least 1/m^(j^(A+4)). The arity bound is unchanged.

## Proof

1. [Keep](Keep.lean) restricts to the initial event and selects a unit-ball
   field for each slot. [Thin](Thin.lean) projects each slot to the large
   eigenvalues of the Gram matrix obtained by grouping the other slots
   with the input. With cutoff δ² for δ = w/(8j), the lost contraction has
   norm at most δ uniformly over both unit balls. The retained dimension
   is at most u/δ². This permits simultaneous scalar regularization before
   the next spectral projection.
2. [Bands](Bands.lean) splits each projected field at covariance threshold
   1/r. At most r eigenvectors are retained on the high side.
   [LowProduct](LowProduct.lean) applies the many-factor estimate to the
   low parts. Their full product after applying the transposed witness
   has mean squared norm at most (w/4)².
3. [Split](Split.lean) changes the slots one at a time. Each difference
   is bounded by the norm of the corresponding one-slot contraction.
   [Select](Select.lean) deduces that some high component has expected
   contraction norm at least w/(2j). Restricting once more makes its
   norm at least w/(4j) everywhere on the new support.
4. [Companion](Companion.lean) replaces the complementary output by a
   Gram square root indexed by the selected factor and the original
   input. This preserves every one-slot contraction norm and hence the
   operator bound. [Extract](Extract.lean) chooses a unit-ball companion
   achieving the contraction norm as a signed overlap.

[Power](Power.lean) verifies that A+4 suffices for the overlap and
low-product estimates. [Growth](Growth.lean) and [Costs](Costs.lean)
bound all thresholds by powers of 2+D/e and 2+D/e+log m. A single
enlargement of H covers the dimension, precision and law-change costs.
