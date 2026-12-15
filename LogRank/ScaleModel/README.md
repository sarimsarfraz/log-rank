# Dimension reduction for the joint moment model

[Model](Spec.lean) requires a single change of law and a single coefficient
array. The new second moments of the field and of its tensor square must be
close in nuclear norm to the two prescribed Grams. The map on coefficients
is the [graded square](../ScaleAlgebra/Graded.lean). This guide identifies
the local results that support the model.

* [Normalize](Normalize.lean) splits the field into an active part and
  a correction. The first map obeys the operator cap after inserting
  the low variables. [Weak correlation](Weak.lean) supplies an atom
  in a dictionary with specified partial coefficient bounds.
* [Finite descent](Fit.lean) and [correction fitting](Correction.lean)
  turn weak correlation into uniform control on a new support.
  [WeakPlan.corrects](Corrects.lean) records the dimensions, coefficient
  bounds, error and change of law. Its hypotheses are collected in
  [WeakPlan](WeakPlan.lean) and [FitReady](Correct.lean).
* [Compression](Compression.lean) reduces the degree using a centered
  field and a bound for [high orders](HighOrder.lean). Both the new
  coefficient bound and the slope in the number of free positions
  are explicit. [The numerical application](../ScaleNumbers/Compress.lean)
  shows how a slope raised to 1 + 1/n suffices, with an additional
  factor of four.
* [The fit budget](../ScaleNumbers/Ready.lean) keeps the coefficient
  sum separate from the dictionary count. The latter can afford a
  larger dependence on the previous coefficient. [The two low-field
  estimate](../ScaleNumbers/Cross.lean) uses the saving from two
  projections, including for odd n.

[The one-step proof](../ScaleStep/README.md) constructs
[NumericStep](NumericStep.lean) from explicit bounds on the initial
and final tiers. This includes [the scalar replacement conditions](ReplaceSpec.lean).
[The affine comparison](../ScaleAffine/README.md) needs a Stein estimate
under future laws. The [polynomial embedding](../ScaleFock/README.md)
gives the same coefficient matrix for both Gram tests.
[PassSpec](PassSpec.lean) describes how the scalar parameters must fit
together over all grades.

## Assembling the proof

1. [The input pencil](../ScaleInput/Main.lean) keeps all other input
   positions together. [GapTest](GapTest.lean) bounds the resulting
   discrepancy. [The Stein argument](../ScaleAdvance/README.md) obtains
   a covariance that works for every admissible later law.
2. [Terminal regularization](../ScaleTerminal/README.md) handles the
   small grades and the transition between passes. [Iteration](../ScaleIteration/README.md)
   reconstructs one family after the last law has been selected.
3. [The schedule](../ScalePass/README.md) gives the parameters uniformly
   in the dimension and accuracy. [Complete](../ScaleBridge/Complete.lean)
   applies [ScaleModel.model](Main.lean) to this schedule and obtains
   both general communication theorems.
4. [The common model](../ScaleCommon/README.md) separately runs the
   iteration at a larger weight budget to treat arbitrary finite
   families and pairs of words.
