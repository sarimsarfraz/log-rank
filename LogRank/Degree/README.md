# A degree test at the given rank

[DegreeSpec](../DegreeSpec.lean) quantifies over simple quotients of
subnormal subgroups of the input group. The order test on a nonalternating
nonabelian factor S is only required when there is a faithful complex
unitary action of dimension d with 1 ≤ d ≤ r². Write L = 1 + log(2r).
The conclusion required in that case is log |S| ≤ L⁴⁰.

* [Test](Test.lean) shows that a uniform bound of 10⁶ log²(2d) on log |S|
  suffices. It uses 4 · 10⁶ ≤ (3/2)³⁸ and L ≥ 3/2, so it includes r = 1.
  Alternating groups of degrees below seven fit the small-order case.
* [Protocol](Protocol.lean) takes the quotient given by the action
  on the active matrix coefficients. Its dimension is at most r.
  The [local profile argument](../LocalProfile/README.md) converts the
  degree test into an order bound for its nonalternating composition
  factors. At a block decomposition the kernel of the permutation
  action is normal, which keeps the factor hypothesis available.
  The [composition argument](../Composition/README.md) supplies the
  parametrization. The width is at most (2r)^40965, and the remaining
  order cutoff is at most L^40965. The last step allows arbitrary
  private maps into G. The parameter r still bounds the full matrix rank.
* [Listed](Listed.lean) discharges the test for the alternatives of
  [LinearSpec](../LinearSpec.lean) by the [linear and symplectic
  bounds](../SimpleDegree/README.md).

See [Degree](../Degree.lean) for the protocol statements and
[Structural](../Structural.lean) for the result combining the
[classical models](../ClassicalDegree/README.md), two specified twisted
matrix models, large special linear subgroups, [separated
sets](../Separation/README.md) and [difference covers](../Difference/README.md).
The choice may vary between composition factors. This does not establish
that every simple group meets the test.
