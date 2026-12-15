# A common covariance through all later changes of law

[Main](Main.lean) reduces [Advance](../ScaleModel/Advance.lean)
to a simultaneous comparison on each fitted residual.
[Comp](Comp.lean) proves that comparison given the Stein identity
on the prepared support. The hypotheses are discharged in
[ScaleModel.Main](../ScaleModel/Main.lean).

* [First](First.lean) reduces the correction to a controlled
  coefficient. [Fit](Fit.lean) then obtains an orthogonality estimate
  that persists under later changes of law.
* [The input pencil](../ScaleInput/Main.lean) holds the other input
  positions together. [The discrepancy theorem](../ScaleModel/GapTest.lean)
  compares the joint test to separated inputs using that pencil.
  [Stein](Stein.lean) combines the discrepancy and the [local terms](Local.lean).
* [Comp](Comp.lean) chooses a single positive covariance before
  quantifying over future laws. [The affine recurrence](../ScaleAffine/README.md)
  converts the estimate into a comparison of polynomial moments.
  [Telescope](Telescope.lean) pays for approximation errors at
  the two compressions. [Lower](Lower.lean) verifies the output
  for the next step.

The order in which the covariance and the future law are chosen matters.
The reconstruction in [the iteration](../ScaleIteration/README.md)
uses the covariance after all later restrictions have been selected.

