# Independent check of the query models

[Statements](Statements.lean) restates all three addition questions for
real-valued functions with values in {−1,1}. Each cost is a minimum over
trees, each measured on actual inputs. The theorems `xor_iff`,
`abelian_iff` and `lift_iff` establish **both directions** of the
translations to [Challenge](../../Challenge.lean). [Main](Main.lean)
then proves all three statements and the explicit two-thirds bounds.

## Actual trees and their costs

* [Tree](Tree.lean) gives the node, its answer type and the subtree
  chosen by each answer. The definitions `run` and `bits` follow the
  execution on one input. Induction on a finite tree works even when
  a query has price zero. An unreachable child can be replaced by a leaf
  if the next query exceeds the remaining budget.
* [Character](Character.lean) uses exactly the finite image of the
  character as its answer set. The price depends on the whole image in
  the given group. [Orders](Orders.lean) proves that the size equals the
  order of the character. Multiplication by a fixed answer permutes the
  image, giving one divisibility. Counting roots of unity gives the
  reverse inequality. The price is exactly the least length of a binary
  string that can encode the answers injectively.
* [Mask](Mask.lean) identifies additive maps with coordinate subset
  sums modulo two via the values on unit vectors. [Walsh](Walsh.lean)
  proves that the corresponding characters occur exactly once each.
  The coefficient equality includes normalization by 2ⁿ, so the
  ordinary real Walsh support has exactly the asserted cardinality.
* [Minimum](Minimum.lean) proves existence of the minima by querying
  the Fourier support. [Binary](Binary.lean) proves that the two costs
  agree on every binary cube, including the one-point cube.
* [Signs](Signs.lean) proves the cost characterizations with literal
  equality of the real sign at the returned leaf. `PDT` counts subset
  parity queries. `CDT` sums character prices. `comm` uses the
  [independent binary communication trees](../PaperAudit/README.md)
  with common output at the leaf.

The reduction to the optimum in lifting uses the minimum protocol in
one direction. In the other, it uses monotonicity of the upper bound
in the budget. Neither direction changes the absolute constant.

