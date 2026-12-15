# Entropy costs for a family of laws

The family argument in [ParkSamples](../ParkSamples/README.md) uses
the following quantities. All logarithms are natural. An additive
subgroup of a binary vector space has log size equal to its dimension
times log 2.

* [Basic](Basic.lean) defines the information loss
  `inter p q` as H(p) + H(q) − H(p ∗ q). It equals H(X | X + Y)
  for independent variables with laws p and q.
* [Projection](Projection.lean) pushes laws through actual group
  quotients. [Size](Size.lean) computes the cardinality of the preimage
  of a subgroup in a quotient.
* In [Smooth](Smooth.lean), adding a uniform element of U to X gives
  entropy H(X mod U) + log |U|. Diminishing entropy increments under
  independent addition imply that `hidden p U` = H(X | X mod U) can
  only increase under convolution.
* A [family](Family.lean) has an index law μ and component laws Pᵢ.
  The quantity h is the mean of H(Pᵢ). The quantity e is the mean of
  `inter Pᵢ Pⱼ` for two independent indices. The condition `Sparse r`
  bounds the mean of `hidden Pᵢ U` by r log |U| for every fixed U.
  Individual components may violate the inequality.

## Choosing the subgroup before the second draw

Fix c > 0. For each p choose U minimizing H(p mod U) + c log |U|,
as in [Minimum](Minimum.lean). Comparison with the zero subgroup gives
c log |U| ≤ H(p). For every q, projection bounds the interaction by
`hidden q U` + H(p mod U). Any V chosen after seeing both inputs
can serve as a competitor for the minimum. This gives

$$
 H(X\mid X+Y)
 \le H(Y\mid Y\bmod U) + H((X+Y)\bmod V) + c\log |V|.
$$

Because U depends only on the first index, the conditional expectation
of the first term over the second index is at most r H(p)/c.
Apply [Marton's projection estimate](../Marton/README.md) to p ∗ q
to choose V. Write D(a) = H(a ∗ a) − H(a). Averaging in both indices
proves [the charge inequality](Charge.lean)

$$
 e \le 12\,\mathbb E_{i,j} D(P_i*P_j)+(r/c+26c)h .
$$

[Regular](Regular.lean) handles a separate optimization. With d = e/h
and h positive, minimize the sum of the projected mean entropy of the
convolutions, (2+d) times the projected mean entropy of the components,
and 4r log |U|. If a minimizer kills all component entropy, the zero
subgroup is also optimal. Thus one may choose a quotient with positive
mean entropy. The interaction ratio is at least d and the two sparsity
parameters for components and convolutions are at most 2r and 4r.
