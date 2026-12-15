# Restricted sums and arbitrary pair weights

Import `LogRank.ParkWeights.Main`. The inputs are a strictly positive
noise law $w$, a number $N\ge1$ of dyadic scales, a finite set $S$
of allowed signals, and bounds $b_i$. The assumption `Weights.LossOn`
requires the two-observation entropy loss at scale $i$ to be at most
$b_i$ for every law supported on $S$.

[Main](Main.lean) proves `Park.restricted_splits`. For any total $h$,
the kernel $k$ from the dyadic prices satisfies

$$
 \sum_{a\in S,\ h-a\in S} k(a,h-a)^2
 \le \exp\left(\frac{D_w(h)+\sum_{i<N} b_i}{N}\right).
$$

The sum may be empty. [Gibbs](Gibbs.lean) normalizes the exponential
weights on the allowed decompositions. [Fiber](Fiber.lean) uses the
telescoping price estimate only on laws with this support.

For the remaining results let $R$ bound $D_w(a+c)$ for $a,c\in S$ and put
$B=\exp((R+\sum_{i<N}b_i)/N)$. The theorem `Park.weighted` permits
arbitrary real pair weights $u$ and any output probability law $\nu$.
For $\mu$ supported on $S$ it gives

$$
 \left(\sum_{a,c} u(a,c) \sqrt{\nu(a+c)\mu(a)\mu(c)}\,k(a,c)\right)^2
 \le B\,\mathbb E_{\mu\otimes\mu}[u^2].
$$

[Pair](Pair.lean) factors the test through the squared operator norm
bound of [DyadicSquare](../DyadicSquare/Weighted.lean).
The theorem `Park.weighted_square` gives the estimate before the
probability test. The more general `Park.Weights.masked` only requires
support on pairs with nonzero input weight. The event version
`Park.weighted_event` allows any subset of $S^2$, and $\mu$ may have
mass outside $S$. Choosing $\nu=\mu*\mu$ recovers the convolution test.
