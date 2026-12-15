# Gaussian common moment model

[Theorem `common_model`](Main.lean) gives absolute constants $0<\alpha\le1$
and $C\ge1$. Take integers $n\ge9$ and $d\ge0$, reals $K\ge2$, $H\ge1$,
and $0<\delta<1$ satisfying

$$
\log K\ \ge\ (2+n+d)^{C\log(2+n)}
             \big(\log(2H)+\log(2/\delta)\big)^C.
$$

For any finite law $\mu$ and at most $H$ real vector fields of dimension
at most $(K^\alpha)^n$ and norm at most one on its support, there are

* a law $\nu$ with $\nu(x)\le \exp(K^{1/4})\mu(x)$, and
* real-coefficient holomorphic vector polynomials $p_i$ of total degree
  at most $n-3$ in one common finite Gaussian vector $g$.

These choices precede **both** words. For every pair $I,J$ of words of
length at most $d$ each, including repetitions and empty words, the
rectangular nuclear norm of
$\mathbb E_\nu f_I f_J^\top - \mathbb E_g p_I(g)p_J(g)^*$
is at most $\delta$. The [full matrix integral](Words.lean) is the
complex cast of a real rectangle, so the real nuclear norm measures the
entire error.

[Theorem `from_transfer`](Rate.lean) fixes $\alpha=10^{-12}c_* e_0$
with $e_0=10^{-4}$ and the same $0<c_*<10^{-3}$ as in
[transfer](../ScaleTransfer/Transfer.lean). The linear estimate controls
the pencil tests and the product estimate supplies extraction at this
exponent. The [common schedule](../ScaleCommon/Schedule.lean) then
provides a single degree and error budget for the whole family.

## Gaussian normalization and proof

[Real](Real.lean) pairs two independent copies of Mathlib's
`gaussianReal 0 (1/2)` and sends them to $z=x+iy$. Each part has mean zero
and variance $1/2$, so $\mathbb E|z|^2=1$. The law of $g$ is a finite
product of these complex laws. [Differentiating](Derivatives.lean)
$e^{t^2/4}$ gives the real moment recurrence. In the
[complex recurrence](Recursion.lean), the contributions from differentiating
$z$ cancel because $i^2=-1$. [Distinct powers](Coordinate.lean) are
orthogonal, and the squared norm of $z^n$ is $n!$.

[Multiplying the coordinate moments](Monomial.lean) gives $\prod_w e_w!$
for matching exponent vectors and zero otherwise. [Additivity](Polynomial.lean)
gives the [integrable polynomial pairing](Integral.lean) for the independent
pairs and for their complex images. [Matrix](Matrix.lean) justifies evaluating
the Bochner integral entry by entry, recovering the
[coefficient model](../ScaleCommon/Spec.lean).
