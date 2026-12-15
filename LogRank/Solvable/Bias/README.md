# Low Fourier weight on a finite solvable group

Import [BiasProtocol.lean](../BiasProtocol.lean) and open
`LogRank.Solvable`. Use the project's unitary Fourier table and real
multiplication-matrix rank. If f is a sign with rank at most r and
total Fourier weight at most C, put L = 1 + log(r + 1) with natural log.

* [Step.lean](Step.lean), `bias_step`, gives a coset with gap at most
  (1 − 1/C) times the original gap. Gap means one minus absolute bias.
* [Bias.lean](../Bias.lean), `low`, iterates the step to a constant
  left coset. [BiasBounds.lean](../BiasBounds.lean), `low_poly`, bounds
  the base-two logarithm of its subgroup index by 274 C L⁵.
* [BiasProtocol.lean](../BiasProtocol.lean), `low_protocol`, gives a
  deterministic protocol using at most 1102 C L⁶ bits.
  `protocol_of_cosets` converts any uniform bound B on log₂ index up
  to rank r into a protocol of cost at most 2 + 2 ceil(log₂ r)(B + 1).

## Why vector stabilizers suffice

By [Orbit.lean](Orbit.lean), every active irreducible representation
has a unit vector v such that the stabilizer of every translate of v
has base-two log index at most `biasCost r`. This uses the eigenvalue
order bound 2r² and the solvable-group small-vector theorem. The whole
representation image may be much larger.

[Frame.lean](Frame.lean) proves the averaged Gram identity. For any
real coefficients t(g), with Φ the normalized Fourier feature and
ρ the representation, it gives

    ‖∑g t(g) Φ(g)‖² = Eₓ ‖∑g t(g) ρ(gx)v‖².

Choose M as the largest absolute conditional mean on all affordable
cosets. Subtract the signed endpoint ±M from f, choosing the sign of
the original mean, to get t. For a fixed x, the orbit vector ρ(gx)v
is constant on each left coset of the stabilizer of ρ(x)v. Hence
we can replace f inside the right-hand sum with its conditional mean
on these cosets. The mean absolute difference from the signed endpoint
is exactly M − |E f|. [Gap.lean](Gap.lean) uses this to bound the
left-hand norm by |G|(M − |E f|). Pair with the Fourier coefficient
and sum over all active blocks. The resulting inequality is

    1 − |E f| ≤ C(M − |E f|).

The minority support estimate forces constancy once the gap is below
1/(r+1). Every translated restriction preserves the rank and Fourier
weight upper bounds. Cost adds down subgroup chains before rounding.
The protocol halves the rank bound from 2ⁿ to 2ⁿ⁻¹ at each round and
uses at most two bits in the rank-one case.
