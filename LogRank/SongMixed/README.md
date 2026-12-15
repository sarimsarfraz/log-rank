# The simultaneous mixed estimate

`LogRank.SongZhang.mixed : Mixed` in `LogRank/SongMixed.lean` proves the
statement of `LogRank/SongZhang/MixedSpec.lean`. It adapts the rectangle
identity and simultaneous estimate in [Song and Zhang, §3.2](https://hexagonmath.org/pdf/2612.01226v1).
This version tests the particular coefficient lists in `Bad`, with a
trace lower bound and a dual trace bound against contractions. The
quadratic estimate is assumed for every real matrix. These restrictions
are explicit in the statement.

* `Minimax` proves a general finite mixture lemma. Separate the interior
  of the small quadratic forms from the convex hull of all upper bounds
  on available matrices. A separator is nonnegative on every nonnegative
  quadratic form. In particular it annihilates skew matrices. Its trace
  representation is symmetric and positive semidefinite with positive
  trace, so normalization gives a contradictory density matrix.
* `Test` takes zero coefficients at all points where a witness is
  unavailable. Thus the law of input vectors stays unchanged. Failure
  of the proposed estimate gives average trace at least 9/40.
  An additive minimax error of 1/10⁶ costs only a factor 11/10 in
  the directional bound.
* `Identity` uses the alternating sum of the four squared signs and
  sums with signed coefficients. Each quadratic array includes one
  inverse diagonal.
* `Moments` controls linear terms using identity covariance. The
  directional inequality gives a contraction after multiplying the
  cross covariance by 300. Its dual trace term costs at most 1/75.
* `Pointwise` bounds each product of traces by 1/125 and one expense
  from each side. The final module integrates both expenses and shows
  that each is at most 1/50. Their combined upper bound of 6/125 is
  strictly below (9/40)².

The local build target is `lake build LogRank.SongMixed`. The axiom
check `#print axioms LogRank.SongZhang.mixed` reports only
`propext`, `Classical.choice` and `Quot.sound`.
