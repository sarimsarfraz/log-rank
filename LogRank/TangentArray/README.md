# From a reusable test to a coefficient update

[Main](Main.lean) proves `trial`. Assume a reusable test, its budget
for the current law and a scalar payoff satisfying the two estimates
in `Pairing`. One trial produces a new law, a single tangent matrix
and a field of new coefficients. The [inductive bounds](../TangentSpan/README.md)
hold on the new law. Its log likelihood cost is at most the trial toll.

## Commutation and errors

* [Pack](Pack.lean) changes the order of the three coordinate indices
  without changing inner products. [Mark](Mark.lean) and
  [Forward](Forward.lean) commute the tangent with fixed linear maps.
  An equality on the input support suffices because the tangent
  vanishes in columns of mass zero.
* [Jet](Jet.lean) treats the product rule for the full array as one
  vector estimate. Under decoding by a matrix M and a scalar H, the
  defect transforms by H² times M ⊗ M on each mark.
  [Products](Products.lean) applies the bounded projected multiplication
  before taking grades. This avoids summing separate errors for all
  pairs of grades.
* [Decode](Decode.lean) lifts each compression to the actual current
  coefficient space. [Combine](Combine.lean) restricts each output back
  to its correct grade. An arbitrary approximating subspace in the
  marked coordinates need not preserve that grade.
* [Rows](Rows.lean) checks the zero top component again after projection
  and bounds the total compression error by (n+1)ε₁. [Realize](Realize.lean)
  then supplies the one-step hypotheses from the estimates on a
  [single common event](../TangentPoint/README.md).

The helper `Pairing` allows the clipping argument to use the relative
growth estimate after any contraction on the test space. A bound just
on the norm of the unmodified tangent output would lose this information.
