# A conditional lower bound for a signed square

Import `LogRank.DyadicCND.Main` and open `LogRank.Dyadic`. These are **conditional** estimates. They do not assert either kernel test for all minimizing laws.

Let $p$ be a law, $w$ a noise law, $d$ its dyadic price, $\mu$ the tilt of $p$, and $u$ any real vector with $u_a^2=\mu_a$. Write $k(a,b)=\exp((d(a+b)-d(a)-d(b))/2)$ and $\Delta=\mathbb E_{\mu\otimes\mu}(k-1)^2$. Take $B>0$ bounding $\sum_a k(a,t-a)^2$ over the full group at every $t$ in the sum of the support of $p$ with itself.

## Extra hypotheses

[Spec](Spec.lean) separates the following two tests.

1. `KernelPositive` requires positive semidefiniteness of $(k(h,a+b)^2)_{a,b}$ on the indices with $p_a p_{a+h}>0$ for every nonzero $h$.
2. `SplitSandwich` requires that $x=k(a,t-a)$, $y=k(a+h,t-a-h)$ and $z=k(h,t-h)$ satisfy $xy\le z\le 1$ whenever both pairs defining $x,y$ are supported.

On a binary group `NegativeType.tests` proves both tests from conditional negative definiteness of $d$. The theorem `negative_iff_cut` characterizes this condition for $d(0)=0$ as a nonnegative linear combination of functions $1-\chi$ with binary characters $\chi$. The proof uses [Walsh expansion](Walsh.lean). Each cut obeys the four-endpoint inequality in [Cuts](Cuts.lean), and its exponential contributes a two-point positive kernel in [Positive](Positive.lean).

## Conclusion

Theorem `cross_obstruction` proves

$$
1 - \sum_t\left(\sum_a k(a,t-a)u_a u_{t-a}\right)^2\le 4B\sqrt\Delta.
$$

For a Boolean function on a finite binary group, take $p$ equal to the squared Walsh coefficients and $u$ equal to the signed square roots of $\mu$. The exact signed identity gives left side $1-Z^{-2}$. Theorem `signed_obstruction` uses the two tests, and `signed_cnd` uses negative type. For the minimizer at $\epsilon=L^{-10}$, $L\ge\max(1000,\log(2r))$, $r\ge2$ bounding the sparsity, $N,T\ge1$ and $2^{N-1}\le L$, `signed_obstruction_scale` and `signed_cnd_scale` give $1-Z^{-2}\le28B/L^4$.

## Proof of the comparison

Expand the signed square over $t,a,h$, and write $F=u_a u_{t-a}$ and $G=u_{a+h}u_{t-a-h}$. Replace $xyFG$ by $z^2 FG$. For fixed $h$, changing variables to $b=t-a-h$ gives the quadratic form in `KernelPositive` at $v_a=u_a u_{a+h}$. Its $h=0$ contribution is one and all other contributions are nonnegative by the first test.

The second test gives $|z^2-xy|\le(xy+z^2)(|1-x|+|1-y|)$. For each $s\ge0$ put $C_s(x,F)=F^2((x-1)^2+s^2)$. [Scalar](Scalar.lean) bounds $2s(z^2-xy)FG$ by $(y^2+z^2)C_s(x,F)+(x^2+z^2)C_s(y,G)$. Summing over the four endpoints and applying the fiber bound gives $4B(\Delta+s^2)$. [Obstruction](Obstruction.lean) optimizes in $s$ without requiring $\Delta>0$.
