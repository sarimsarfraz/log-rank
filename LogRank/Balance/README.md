# Choosing a new law by finite entropy maximization

The theorem [factor](Factor.lean) is uniform over finite commutative
monoids, including noncancellative ones. Write p for the original
probability, D = 10¹¹ d, L = 10⁴ D², 10¹⁵ D² ≤ log K ≤ 10²⁰ D³.
The support has size at most K^d. Assume the short observation bound
and the complement decoder at every law with the same support that
is bounded above by exp(L) p. Then there exist a law μ of that form
and a nonnegative function V with

    ∑_{a,b} (√(μ(a)μ(b)) − p(a)p(b)V(a+b))² ≤ exp(−190 D).

## The variational argument

Take θ = (p+μ)/2, let wᵢ be the i-step ordinary θ walk, and average
uniformly over 0 ≤ i < N = ceil(exp(500 D)). Maximize

    H(μ) + 2 E_μ log p + average_i 2 H(wᵢ₊₁)/(i+1)

over laws with μ(a) between p(a)² exp(−log |M|−2) and p(a) exp(L).
Here M is the finite monoid. Off the support both bounds are zero.
This compact set contains p. The derivative on transferring mass
from b to a is the difference between the two scores

    s(a) = 2 log p(a) − log μ(a) + B(a),
    B(a) = average_i [E_{q∼wᵢ} (−log wᵢ₊₁(a+q)) − H(wᵢ)].

[Variation](Variation.lean) differentiates signed convolution powers.
A zero at an unreachable sum stays zero under all variations supported
on the same alphabet. [Gradient](Gradient.lean) therefore needs no
differentiability of the entropy summand at zero. [Potential](Potential.lean)
computes the derivative, and [Box](Box.lean) takes its right limit.

The averaged entropy and decoder bounds give E_p B ≥ H(p)−L/2.
Gibbs' inequality gives max s ≥ −L/2. Since B(a) ≤ −log θ(a),
every upper boundary score is at most 1−L, and the minimum score is
at most 1. The trivial lower bound B(a) ≥ −log |M| makes every
positive lower boundary score at least 2. A transfer from a minimum
to a maximum is therefore feasible. At the optimum the derivative
cannot be positive. All supported scores are equal by
[Critical](Critical.lean), so the exact relation is

    μ(a) = p(a)² exp(B(a)) / Z,      Z ≥ exp(−L/2).

[BalanceWalk](../BalanceWalk.lean) compares B with the divergence
of a one-letter insertion and controls the cost of noninjective
shifts by the complement decoder. This yields the common multiplier V.
The entire argument uses finitely many ordinary convolutions.
