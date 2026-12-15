# The cube-root bound for arbitrary Boolean matrices

[The assembled Lean proof](../SongZhang.lean) establishes the communication bound of
[Zhao Song and Xinzhi Zhang, *Communication is Bounded by Cubic Root of Rank*](https://hexagonmath.org/pdf/2612.01226v1).
This guide describes the Lean proof, including its different intermediate arguments.
The build requires no external file from the preprint.

## Statement

Take any finite types $X,Y$, a Boolean function $f$ on $X\times Y$,
and an injective map $g$ from the two values to the reals. Write $r$ for
the real matrix rank of $(g(f(x,y)))_{x,y}$. The theorem
`LogRank.SongZhang.cube_root_total` gives an absolute $C\ge 1$ and, for every
such input, a deterministic binary protocol of cost at most

$$ C r^{1/3}\log^7(2r). $$

The cost counts bits in the worst case. Each leaf has a common output.
Logarithms are natural. Lean defines $\log 0=0$. When
$r=0$ the matrix has only zero entries and the proof gives a zero-bit
protocol, also covering empty domains. `cube_root_arbitrary` gives the
positive-rank version. `cube_root` gives exactly the interface in
[the tensor-power specifications](../PowersSpec.lean).
The estimate for unrestricted matrices still has a polynomial factor in $r$.

## From a sign matrix to a rectangle

[Regularization](../SongRegular/README.md) changes each margin of an arbitrary
product distribution at controlled likelihood cost.
[Weighted singular coordinates](../SongBridge/README.md) give two families
$u_x,v_y$ whose second moments are identity matrices under the new laws
$\mu,\nu$. With $\Sigma$ the positive diagonal of singular values and
$s_x=\Sigma u_x$, we have $s_x^\top v_y=\pm1$ for every pair and
$\operatorname{tr}\Sigma^2=1$. The prepared laws obey the quadratic
variance estimate in [Basic](Basic.lean).

[Rectangles](Rectangles.lean) proves the product-mass guarantee formulated
in [RectangleSpec](RectangleSpec.lean) from three inputs. The final wrapper
supplies proofs of all three.

* [Mixed](../SongMixed/README.md) finds a side with a certificate $Q$.
* [Overlap](../SongOverlap/README.md) gives progress for Gaussian observations
  and interpolation maps satisfying a transport identity.
* [The final prediction step](../SongBridge/README.md#the-final-prediction-step)
  converts a low-risk observation into a monochromatic rectangle.

The [protocol construction](../SongBridge/README.md#communication) transfers
the rectangle back to the original laws, converts between encodings, and
recurses on strips of smaller rank.

## Information cost of finite Gaussian observations

[Gaussian](Gaussian.lean), [Energy](Energy.lean) and [Coupling](Coupling.lean)
use the finite density matrix

$$ \rho_{xy}=\sqrt{p_xp_y}\exp(-a\|z_x-z_y\|^2/2). $$

The squared entries of $\sqrt\rho$ form a symmetric coupling with both
marginals $p$. An outcome gives a posterior on the other coordinate.
Its information cost is bounded by the von Neumann entropy of $\rho$
using the measurement inequality proved in the project. For points in
dimension at most $d$ and $d\ge1$, the entropy is at most

$$ 2+\log(2d)\,a\,\mathbb E_p\|z_x\|^2. $$

Expand the kernel into positive semidefinite terms of degrees $m\ge0$.
Each term has a decomposition into at most $d^m$ rank-one matrices.
The spectral estimate for its contribution to entropy charges
$m\log(2d)$ per unit trace plus $2^{-m}$. The expected degree is
$a\,\mathbb E_p\|z_x\|^2$. The sums are proved convergent in Lean.
Neither full support nor a cap on the individual norms is required.

## Refining a column observation at an anchor

Let $d$ be the number of singular coordinates and $n\ge d$ the parameter
of the prepared theorem. Put $k=1000 n^{1/3}$, $w=n/k$, $M=n^{16}$. Set

$$ R=\Sigma^{-2}, \qquad W=I+\Sigma^{-1}Q\Sigma^{-1}+R/d. $$

[System](System.lean) shows that $\mathbb E_\mu s_x^\top W s_x=3$.
At least half the rows both pass the mixed test and have energy at most 17.
For such an anchor $x$, write $a_i=(s_x-s_i)/2$ and let $A$ have rows
$a_i^\top$. Start with $F_0=W$. In [Model](Model.lean) the next quadratic
form is the minimum over $c$ of

$$ z^\top Wz+
c^\top\bigl(k K_j^{\circ 2}+k^2 K_j^{\circ 3}\bigr)c+
M (z-A^\top c)^\top R(z-A^\top c), \qquad K_j=A F_j A^\top . $$

The powers are entrywise. [Least](Least.lean) proves attainment and handles
possible singularity. [Fit](Fit.lean) and [FirstTrace](FirstTrace.lean)
bound $\operatorname{tr}(F_1^{-1})$ by $10^8w$. Otherwise the minimizers
on the rows of the trace-normalized inverse would violate the mixed test.

After multiplying $v_y$ by the anchor sign, its evaluations on the $a_i$
are binary. For two such evaluations their difference equals its cube.
[Commutator](Commutator.lean) and [Binary](Binary.lean) use this identity to
control the mean posterior variance of any linear combination by cubic
moments. [Prediction](Prediction.lean) and [PredictAll](PredictAll.lean)
apply this estimate successively to refine an arbitrary existing observation.
After $j=50\lceil\log(2n)\rceil$ steps and revealing the anchor sign, the
average posterior covariance $C'$ is at most $(5/M)F_{j+1}$ and vanishes
on $s_x$. Each previous prediction can only improve.

## Transport and the metric update

[Expansion](Expansion.lean) controls $K_{j+1}$ by the entrywise exponential
of $t K_0$, where $h=2000\lceil\log(2n)\rceil^2$ and $t=128k(h+2)$.
The proof expands one pending factor at a time in depth-first order. For
$m$ factors after $s$ operations the charge is $3^s k^m$. Each of the
three branches pays one third. At the cutoff $m\ge h$ the list of pending
factors has length at most $2(j+1)+1$. The coarse bound on these factors
costs at most $8^m$, so the degree-$m$ coefficient of the exponential
suffices. [Scale](Scale.lean) verifies the numerical inequalities.

[Interpolation](Interpolation.lean) constructs $J_i(a)$ by finite least
squares on the Gaussian Gram matrix of $z_x=W^{1/2}s_x/2$. Repeated points
are allowed. [Transport](Transport.lean) completes the square using additional
points indexed by $X\sqcup(X\times X)$, proving the factorization needed
in [OverlapSpec](OverlapSpec.lean). [Anchor](Anchor.lean) and
[Refinement](Refinement.lean) give
$\operatorname{tr}(J_x(t)^\top J_x(t) C')\le40d/M$ at each good anchor.

## Closing the descent

Write $C_0$ for the overlap constant, $L=\log(2n)$ and
$B=10^8 C_0 k L^4$. [Iteration](Iteration.lean) uses a current row law $p$,
a metric $D\succeq I$, and a column observation $o$. Its score is

$$ 4 C_0 \log^2(2d)\log(1+F(p,D))
  +\frac{D_{\rm KL}(p\Vert\mu)+\operatorname{cost}(o)}{B}. $$

The initial law conditions on good rows. [Budget](Budget.lean) gives an
initial score at most $100 C_0^2L^3$. Until at least half the rows are
ready, the overlap estimate decreases the first term by at least four in
expectation. Row and column information each cost at most one unit of score.
[Descent](Descent.lean) selects a positive-probability anchor decreasing
the combined score by at least one. The invariant

$$ \operatorname{tr}(D\,\operatorname{cov}(o))
  + (40 C_0 n^9/M)\operatorname{score} \le d+1 $$

survives each metric update. Since the score is nonnegative, a valid state
within one of its infimum must be terminal. At termination the ready rows
have average posterior variance at most $1/(64d)$ each. The final prediction
step yields the desired rectangle.

The prepared theorem uses coefficient $10^{16}C_0^3$ for
$n\ge\lceil10^{18}+10^6 C_0\rceil$. The protocol argument absorbs the
remaining bounded-rank range into a universal constant.

## Local checks

`lake build LogRank.SongZhang` builds the assembled proof. After
`import LogRank.SongZhang`, these checks each give only
`propext`, `Classical.choice`, and `Quot.sound`.

```lean
#print axioms LogRank.SongZhang.Gram.rectangles
#print axioms LogRank.SongZhang.cube_root_total
#print axioms LogRank.SongZhang.cube_root_arbitrary
#print axioms LogRank.SongZhang.cube_root
```
