# Clipping after decompression

[Main](Main.lean) supplies the payoff needed in the [trial
theorem](../TangentArray/Main.lean). It uses a single metric and a single
positive contraction N picked before the trial changes the law.

* [Gram](Gram.lean) replaces any rectangular contraction M by the square
  root of MᵀM. The norms agree before and after applying the tangent in
  each marked coordinate. Thus the square relative growth estimate works
  for all rectangular images. Equality of the input fields is needed only
  on the old support, since the tangent is zero in the remaining columns.
* [Physical](Physical.lean) uses a stored field y with physical coordinates
  2My. Isometric decoding preserves the norm of the test. The derivative
  norm and its unclipped pairing each acquire exactly the factor two.
* [Loss](Loss.lean) moves the missing factor I−N across the inner product
  and through the tangent. The input loss has root mean square at most
  w/(4G₀). Relative growth bounds the derivative loss by w/2.
  Cauchy–Schwarz transfers this to the expected payoff.

The second moment estimate uses the contraction directly. All changes of
law used for the two moments are quantified in the resulting `Pairing`.
The [block argument](../TangentRun/README.md) supplies these hypotheses.
