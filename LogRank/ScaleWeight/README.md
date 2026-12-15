# Subtraction for several output positions

For one output position split the input into V and U, and the output into W
and the remaining Z. Given a map C, [one_cut](Main.lean) constructs a map
D and a list of tests on U. It states both the error on the original law
and the error after a controlled change of law. The budget and all field
hypotheses are arguments of the theorem.

## One position

* [Flattening](Basic.lean) rearranges the entries of
  √μ(x) √μ(y) C(v(x) ⊗ u(y)) into a matrix with axes (x,W) and (y,Z).
  [Truncation](Truncation.lean) keeps only singular values larger than κ.
  When C has operator norm at most R, [factorization](Factors.lean) uses
  at most (R/κ)² terms with factor norms at most R/κ. The flattened
  residual has operator norm at most κ.
* [Comparison of the factors](Comparison.lean) and [subtraction](Subtraction.lean)
  give error at most 2κ between the common-input average for D and the
  independent-input average for C. This uses the mixed tail of the pair
  belonging to the selected position.
* The [block energy bounds](Energy.lean) and [finite slice argument](../ScaleSlice/README.md)
  produce a [gauge](Gauge.lean) on the residual C−D. Its [complex version](Complex.lean)
  costs 18κ with the complementary vector fixed. [Freezing that vector](Freeze.lean)
  costs another κ under the replacement hypothesis. The sum is an
  estimate on the **mean of the norm**.

## Simultaneous use

[Reindexing](../ScaleAssemble/Slots.lean) lets us form a [family](../ScaleAssemble/Family.lean)
of maps Dⱼ, each constructed from C. If the discrepancy is at least τ in
absolute value and 2κ times the number of positions is at most τ/4,
the common-input average for C−Σ Dⱼ has [magnitude at least 3τ/4](../ScaleAssemble/Signal.lean).

For the reverse comparison each Dⱼ is compared to C using its own
gauge. This avoids any assumption on the cut of Dᵢ at a different
position j. [Regularization of the complex products](../ScaleProduct/Main.lean)
provides one law for all the [complement tests](../ScaleProduct/Spec.lean).
[Recovery](../ScaleAssemble/Recovery.lean) sums the errors under the
specified law and unit-ball constraints. A common phase with projected
value at least 3d on the support and total error at most d imply an
adjusted mean of magnitude strictly larger than d.
