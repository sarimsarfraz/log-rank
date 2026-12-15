# Independent check of the matrix statement

[Main](Main.lean) proves the scale theorem and its subpower consequence
in terms of a literal zero–one matrix M and its real rank. The quantity
D is the least height of an actual binary tree computing M. Every
probability law on index pairs has a monochromatic rectangle of the
specified mass, with both sides nonempty.

## What is equivalent

[Equivalence](Equivalence.lean) proves the translations in both
directions without invoking the scale theorem.

* `Tree.budget_iff` identifies the [protocol predicate](../../Challenge.lean)
  with a finite labelled tree of height at most the budget. The node
  chooses one sender and one bit of that sender's input.
* `Tree.budget_iff_cost` measures only paths reached by actual inputs.
  Truncating at the worst-case budget preserves the answers and removes
  any deeper unreachable branches. `optimal_semantics` identifies the
  least such budget, even for an empty input set.
* `equivalence` uses literal zero–one matrices and arbitrary joint laws.
  In the forward direction, decoding and re-encoding gives M exactly.
  The same two constants work. The positive mass bound forces both
  sides of the rectangle to be nonempty. Monochromaticity includes
  entries of zero mass.
* `equivalence_nonempty` still holds if only the protocol bound on
  nonempty matrices is assumed. Every labelled binary protocol gives
  the [joint-law rectangle](../ScaleBridge/Heavy.lean) by following
  a heavier child at every bit. An empty product admits no probability
  law of total mass one.
* `rank_le_succ` uses the affine change between encodings. Rank can
  increase by at most one in either direction. `rate_shift` uses both
  inequalities and changes C,c to 2C,c/2. It makes no global monotonicity
  assumption about the composite rate.
* `subpower_equivalence` covers all ε > 0. At positive rank r the
  change costs a factor at most 2^ε. [Rank zero](../SongBridge/Total.lean)
  gets its own zero-bit proof.

## How much this rate implies

[The upper comparisons](../ScaleAsymptotic/README.md) and
[the lower comparisons](Limit.lean) locate the **scalar rate** between
exp((log r)^b) for every 0 < b < 1 and r^(1/(log log r)^A) for every
fixed A. Each comparison holds as a little-o relation in the appropriate
direction. The limitation concerns the growth of this upper bound. It
does not give a lower bound on deterministic communication.

