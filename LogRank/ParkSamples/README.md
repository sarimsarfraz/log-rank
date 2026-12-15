# Rigidity and dimension-free entropy quotients

Import `LogRank.ParkSamples.Main` and open `LogRank.Park`.
The ambient group is finite abelian and satisfies x + x = 0.
All entropies and log sizes use natural logarithms.

For a [family of laws](../Park/README.md) of mean entropy h, let e be
the mean deficit H(X) + H(Y) − H(X + Y), averaging over two independent
component indices. Suppose every subgroup U hides at most λ log |U|
entropy on average, where λ > 0. [Family.rigidity](Rigidity.lean) gives

$$
 e\log(1/\lambda)\le 149(\log 2)h.
$$

The statement covers h = 0. The special case of a single law is
`Park.rigidity`. The proof follows the iteration of
[Josiah Park, Theorem 8.2](https://arxiv.org/pdf/2610.38525).
The constant there is 320. Here the stronger numerical estimate comes
from the [projection bound](../Marton/README.md), the subgroup
selection in [Charge](../Park/Charge.lean), and tracking the allowed
number of steps down to the endpoint d = 1.

For every ε > 0, [Family.exponential](Main.lean) provides a subgroup U
with log |U| ≤ 2^(149(1+ε)/ε) h. The projected mean entropy h′ satisfies
h′ ≤ (1+ε)(h′ − e′) ≤ (1+ε)(h − e).
In particular, for a single law p the quotient entropy is at most
(1+ε)(H(p ∗ p) − H(p)). The last comparison uses monotonicity of
hidden entropy under convolution.

## The four-sample step

1. [Two](Two.lean) and [Posterior](Posterior.lean) draw two components
   independently, draw values, and use the conditional law of the first
   value given both indices and the sum. This posterior family has mean
   entropy e and inherits averaged sparsity. The family of independent
   sums has mean entropy 2h − e.
2. [Grid](Grid.lean) and [Bridge](Bridge.lean) work with four arbitrary
   component laws. Given both row sums, the first column sum has the
   law of a convolution of two posteriors. The other crossed sum is a
   translate of it in exponent two.
3. [Split](Split.lean) applies the conditional entropic
   Balog–Szemerédi–Gowers inequality. [Average](Average.lean) then
   permutes four independent component indices. For R and Q the
   interactions of the sums and posterior families, the mean doubling
   increment of sums of two posteriors is at most 3(R + Q − 2e).
4. [Growth](Growth.lean) uses c = d/3072 in the charge bound for the
   posterior family. After [regularization](../Park/Regular.lean),
   whenever e ≥ dh > 0 and 2²¹ λ ≤ d², one of the two families has
   interaction ratio at least d + d²/73 with sparsity at most 4λ.
5. [Iteration](Iteration.lean) proves that 2¹⁹ λ 4ⁿ ≤ d² implies
   nd ≤ 74(1 − d). [Rigidity](Rigidity.lean) chooses the first
   integer above 74(1 − d)/d. The remaining logarithm is controlled
   by log x ≤ x − 1 at x = 1/(4d).
