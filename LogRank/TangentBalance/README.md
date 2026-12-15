# Balanced initial data for tangent blocks

[Spec](Spec.lean) separates the obstruction `Exclude` from the sign input.
[Main](Main.lean) proves `rectangles` from that obstruction. If the obstruction
holds for every fixed comparison coefficient and precision exponent, some
absolute exponent N suffices for every pair of laws on the rows and columns
of every finite sign matrix of real rank at most R. The hypotheses are
K ≥ 2, an integer D ≥ 2, R ≤ K^D and log K ≥ (2+D)^N. The output is a
monochromatic rectangle whose mass for each law is at least
exp(−(K log R + K/2 + 5)).

## The reduction

* [Budget](Budget.lean) verifies the rank union bound required by the
  [balance dichotomy](../ScaleBalance/Rectangle.lean).
* [Matching](Matching.lean) takes the second alternative and extends its
  vector fields by zero off the corresponding supports. The new fixed
  covariance Θ has trace at most four. Write b = K^(1/4). Every allowed
  change on the evolving side leaves the two covariances within 16/b in
  trace norm. The original sign identity gives tr(Θ E ttᵀ) = 1/L² < 64/b.
  Testing their difference by Θ therefore gives ‖Θ‖_F² ≤ 128/b. This
  argument works without rescaling and includes singular covariances.
  The same matching estimates and the square root perturbation inequality
  give the initial lower bound 1/2 on the nuclear pairing.
* [Projection](Projection.lean) uses the row span of the centered,
  probability-weighted square samples. The same sign identity makes the
  projection kill every evolving square. Its orthogonal remainder on the
  fixed side has norm at most ‖Θ‖_F ≤ K^(−1/16).
* [Regular](Regular.lean) applies scalar regularization to half the fixed
  field. The [pencil estimate](../ScaleCuts/Pencils.lean) at rate 1/8
  applies to two copies of this field. [Relative](Relative.lean) converts
  the tests to a positive-order estimate with trace error at most η²,
  simultaneously at every permitted η and with the same coefficient M.
* [Start](Start.lean) stores the initial rows in degree zero for any mark
  space and degree bound. The lower pairing and exact vanishing of the
  projected coefficient square persist after any change costing at most b.
  [Reduction](Reduction.lean) assembles these facts into `prepare` and
  combines them with the balance dichotomy.

Since tr Θ ≤ 4, the upper bound on a nuclear pairing for a coefficient
stack of Frobenius norm H is 2H.
