# Descent from the inverse theorem

[Bounds](Bounds.lean) constructs a constant left coset and a deterministic
protocol, both at cost at most

    max(B^218, exp(10^17 log(2r)^(2/3))).

Here r bounds the real rank of the full sign multiplication matrix and
B ≥ 1 bounds the natural log order of every nonabelian simple section of
the ambient group. For the unconditional results, [SectionGroups](../SectionGroups.lean)
applies the [inverse theorem](../Sections/Inverse.lean) to this deduction.

## Scale and potential

* [Parameters](Parameters.lean) keeps a common scale K for all restrictions.
  It can be enlarged until B ≤ K^7. A large Fourier magnitude, above K^501,
  then forces a violating subgroup in the [inverse test](Spec.lean).
* [Drop](Drop.lean) passes to a subnormal refinement within that subgroup.
  The resulting restriction costs at most K^1017 bits and decreases the
  logarithmic degree potential by one in the chosen units.
* Below the magnitude threshold, [VectorCost](VectorCost.lean) supplies
  a vector for each supported irreducible. Every translate has stabilizer
  of log index at most K^18 bits. [Bias](Bias.lean) uses the endpoint
  of the conditional means to decrease the gap to a constant sign.
* [Potential](Potential.lean) reserves the full low-magnitude budget while
  the magnitude is high. A single real potential decreases by at least
  one at each nonterminal step. [Descent](Descent.lean) obtains a
  constant coset of log index at most K^1521 bits.
* [Protocol](Protocol.lean) uses a fixed rank ceiling and recurses on the
  logarithm of the current rank. Two-sided translated restrictions are
  handled with the same scale since the section bound passes to subgroups.
  The protocol costs at most K^1523 bits. Rounding the exponent up to
  1526 = 7 · 218 gives the displayed estimate.

[Corollaries](Corollaries.lean) treats finite real and complex ranges by
interpolation, and arbitrary ordered products of subgroups by pullback
to a direct product. Each player may use a different cover.
