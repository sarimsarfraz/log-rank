# The off-diagonal dyadic price operator

[Main](Main.lean) proves `LogRank.Dyadic.Gram.sparse_gram` under the
regular minimizing-noise hypotheses. Write $d$ for the price, and let
$V$ be convolution with $v(t)=\mathbf1_{t\ne0}e^{-d_t}$. Then

$$
  \|V f\|_2\le \frac{96\log(2r)}L\|f\|_2
  \quad\text{whenever } |\operatorname{supp}(f)|\le r.
$$

The norm on the left includes the entire group. In particular this
bounds the operator norm of any principal submatrix on at most $r$
indices. For every law $\mu$ on at most $r$ letters and both $k=1,2$,

$$
 \sum_{t\ne0} e^{-d_t}
      \left(\sum_a\sqrt{\mu(a)\mu(a-t)}\right)^k
 \le \frac{96\log(2r)}L .
$$

Indeed pair $V\sqrt\mu$ with $\sqrt\mu$ and use that affinities are
in $[0,1]$. The specialization to the tilted law is `tilt_affinity`.

## Proof

[Convolution](Convolution.lean) uses Cauchy–Schwarz on the input support
and translation symmetry to give
$\|V^n f\|_2^2\le r\|f\|_2^2 v^{*2n}(0)$.
[Energy](Energy.lean) proves log-convexity of the squared norms by
self-adjointness and gives
$\|V f\|_2^{2n}\le\|f\|_2^{2n} r v^{*2n}(0)$.
[Scale](Scale.lean) uses the nonzero-letter block argument from
[DyadicMoments](../DyadicMoments/Blocks.lean) and
[ParkMany](../ParkMany/Main.lean) to bound
$b^{2n}v^{*2n}(0)\le e$ for $2nb\le L$.
[Sparse](Sparse.lean) takes $n=\lceil (2/5)\log(2r)\rceil$ and
$b=\lfloor L/(2n)\rfloor$.

The weight here is the exponential of a KL price. Replacing it by the
squared Hellinger affinity of another noise would require a separate
comparison.
