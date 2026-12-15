# Terminal regularization

[Main](Main.lean) exports the two terminal arguments of the dimension
iteration. Their interfaces are [SmallEnd](../ScaleModel/PassSpec.lean),
[Promise](../ScaleModel/Family.lean), and
[Terminal](../ScaleModel/Tape.lean).

* [small](Small.lean) applies at grades 9 through 20. Linear concentration
  bounds the mean square error of each field by its dimension times the
  directional variance. Constant polynomials at the means then give the
  required mixed moments by [telescoping](Words.lean).
* [terminal](Main.lean) takes the numerical tail conditions of a pass and
  a promise for a smaller maximum grade. It gives a single law and a
  single polynomial family for all permitted observations of the tape.
  A recorded map remains linear in the fixed vector. Its polynomial degree
  has one unit in reserve for a new Gaussian coordinate.

## Proof map

1. [Source](Source.lean) includes the last argument of the active map in
   the low variables. For a recorded map, its last argument remains free.
   [Refresh](Refresh.lean) regularizes the individual low variables and
   each whole tensor word together.
2. [Bins](Bins.lean) assigns each eigenvector a spectral grade. The
   [first bin](Spectral.lean) contains eigenvalues above the inverse
   ninth power of the scale. Grade j for 10 ≤ j ≤ b has covariance
   bounded by T^(1−j), where b is the next maximum grade. The last bin
   uses the full ambient dimension bound.
3. For target grade i, a term is discarded when the sum of j−1 over
   its nonconstant slots exceeds i. [Discard](Discard.lean) applies the
   product estimate at a fixed last vector and the operator estimate to
   the projected word. The resulting exception bound is uniform over
   the entire unit ball. [Exceptional](Exceptional.lean) combines the
   bad events and the first-bin error estimates, retaining probability
   at least one half under the regularized law.
4. [Prune](Prune.lean) replaces first-bin positions by means in the
   surviving terms. [Error](Error.lean) controls this substitution
   pointwise. Every surviving term has total weight at most i−4.
5. [Smaller](Smaller.lean) keeps the low components and the new spectral
   coordinates in one collection. [Substitution](Substitution.lean)
   pulls mixed tests back along the tensor products of coefficient
   matrices. [Comparison](Comparison.lean) combines the recursive
   tolerance and the uniform pruning errors.

The argument works before introducing the new Gaussian coordinates.
In particular, the discarded terms are controlled on the original
projected words before the first-bin means are inserted. This keeps
the scalar regularity required by the operator estimate.
