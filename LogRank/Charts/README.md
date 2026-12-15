# Transfer from a parametrization to communication

[ChartSpec](../ChartSpec.lean) states the construction hypothesis
`PolynomialCharts` and the desired parameter-free finite group bound.
[Charts](../Charts.lean) proves the implication. The construction for
all finite groups is a separate problem.

* [Active](Active.lean) forms a direct sum of the irreducibles with
  nonzero Fourier coefficients, each used once. Their dimensions sum
  to at most the rank of the original full sign matrix. The sign
  function belongs to the span of the matrix entries.
* [Faithful](Faithful.lean) passes to the image in the group of units.
  The Boolean output factors through the quotient, and the resulting
  representation is faithful and unitary.
* [Entries](Entries.lean) tracks one space containing the entries of
  every left translate of a rectangular matrix of functions. Products
  of matrices on independent variables multiply the dimension bounds.
* [Pullback](Pullback.lean) takes arbitrary surjections a and b from
  finite groups G and H into P. The Boolean function F on G × H has
  value f(a(s)b(t)) at (s,t). If the two translation spaces have
  dimensions at most d and e, the full real rank for F is at most de.
  This follows from [Tensor](Tensor.lean) and scalar extension.
  Alice and Bob can privately choose preimages of their inputs and
  apply the protocol on (s,1) and (1,t). This is why the maps need
  no homomorphism property.
* [Protocol](Protocol.lean) applies the section theorem to the full
  product. [Scale](Scale.lean) proves that the polynomial loss in
  dimension and polylogarithmic section parameter both fit inside
  the claimed two-thirds exponent.
