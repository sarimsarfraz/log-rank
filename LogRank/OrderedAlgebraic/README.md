# Ordered sums on line-free algebraic sets

For finite inputs, let s₀, …, sₘ be a path in a real vector space,
starting at zero. Assume Bob can compute each increment with at most
c bits of deterministic communication. All four theorems below compute
the entire endpoint sₘ for Bob. The path, the equations and the
ambient subspaces in the hypotheses can vary with both inputs. No
communication of real numbers at unit cost is assumed.

With d = ⌈log₂(2+m)⌉ + c, the bit bound is (8192 d³)ᵉ.
The degree t is positive. All subtractions in the exponent are
natural-number subtractions, with minimum zero.

| Theorem | Hypothesis | Exponent e |
| --- | --- | --- |
| [`algebraic_sums`](Protocol.lean) | [Lifted span](Spec.lean) of dimension ≤ k with no affine line in its inverse image | k−1 |
| [`lifted_sums`](Protocol.lean) | [Ordinary monomial matrix](CoordinateSpec.lean) of rank ≤ k and a line-free polynomial zero set through each path | k−1 |
| [`variety_sums`](Protocol.lean) | [Real coordinates](VarietySpec.lean) of dimension n and a line-free polynomial zero set through each path | binom(n+t,t)−2 |
| [`intrinsic_sums`](Intrinsic.lean) | [Each path's own span](IntrinsicSpec.lean) of dimension ≤ n, with polynomial constraints excluding lines inside this span | binom(n+t,t)−2 |

The first and last statements allow an infinite-dimensional ambient
vector space. The final one permits equations in arbitrary linear
observations. Its zero set can contain lines elsewhere. The observations
and polynomial family can both vary with the input pair. In all
statements the degree bound applies to each equation separately.

## Proof and checks

[Spec](Spec.lean) lifts a vector to all ordered products of t affine
functionals. Repeats and the constant one are allowed. The lift lives
in a function space whose dimension need not be finite. Each path
span is finite-dimensional because it has only m+1 generators.

* [Test](Test.lean) proves that translation preserves independence, that
  two samples give a witness precisely when different, and that k+1
  witnesses cannot occur if the lifted dimension is at most k. It uses
  determinant minors for small degrees and individual interpolation
  probes otherwise. This avoids a projection argument for the detector.
* [Alignment](Alignment.lean) extends the relative positions at one
  marker to a translation taking a whole window into the span of the
  second input's window. Two markers give a forward and a reverse
  translation. Their sum preserves the first window in the forward
  direction. [Line](Line.lean) uses the same Lagrange coefficients
  on every coordinate to extend t+1 integral translates to a full
  line. The no-line hypothesis makes the sum zero, giving Bob a
  unique displacement between the markers.
* [Main](Main.lean) verifies the abstract communication hypotheses.
  [Protocol](Protocol.lean) then invokes [the interval induction](../Ordered/Induction.lean).
* [Dimension](Dimension.lean) expresses all lifted coordinates as
  linear combinations of ordinary monomials. [Coordinates](Coordinates.lean)
  recovers the ordinary monomials as individual coordinates, proving
  exact rank equality. Its monomial table uses multisets with t entries.
  A repeated variable contributes its power and a blank contributes 1.
* [Equation](Equation.lean) represents every multivariate polynomial of
  total degree at most t by a linear functional on the lift.
  [Characterization](Characterization.lean) proves the converse in
  ordinary finite coordinates. Thus the inverse image of the span is
  exactly the common zero set of all degree-bounded equations vanishing
  on the path.
* [Variety](Variety.lean) saves one dimension in a nonzero ambient space.
  If every monomial direction occurred in the span, its inverse image
  would contain every line. [Restriction](Restriction.lean) uses the
  degree-one coordinates to put the inverse image inside the path's own
  span. [Intrinsic](Intrinsic.lean) counts monomials on that smaller
  space and proves the same saving there.

For the whole chain build `LogRank.OrderedAlgebraic.Intrinsic`.
The first three statements are available by importing
`LogRank.OrderedAlgebraic.Protocol` alone.
