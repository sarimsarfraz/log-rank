# Variational dyadic noise

Import `LogRank.DyadicNoise.Main` and open `LogRank.Dyadic`. The results hold on every finite abelian group. Entropies and logarithms use nats. The binary hypothesis is needed elsewhere to supply the spectral mass bound and the signed convolution identity.

## Main results

* `Spec` defines the translation cost `D`, the mean cost `price` at times $2^i$ for $0\le i<N$, the weight `k`, the normalizer `Z` and the law `tilt`. The top time is $t=2^{N-1}$. With $q=w^{*t}$ and $q_*=q^{*T}$, the potential is $\log Z+(\epsilon/2)H(q)+(\epsilon/(2T))H(q_*)$.
* `exists_minimum` gives a strictly positive minimizing law whenever the positive support of $p$ generates the group, $N\ge1$ and $\epsilon\ge0$. The comparison in `Minimum.le` ranges over all strictly positive laws.
* `Minimum.bound` gives a potential at most $20\log(2r)$ when $r\ge2$ bounds the number of positive masses, $\epsilon\ge0$ and $\epsilon t\le1$. `Minimum.logZ_le` gives the same bound on $\log Z$. The lower bound is `logZ_nonneg`.
* `Minimum.stationary` gives equation (3) of the dyadic walk for every translation when $T\ge1$. `Minimum.pointwise` gives $\mathbb{E}_{a\sim\mu}(k(a,b)-1)^2\le\epsilon tD(w,b)$ for every $b$, with $N,T\ge1$ and $\epsilon\ge0$.
* `Minimum.bounds` gives $D(w,a)\le48\log(2r)$ on the support and $D(w,a+b)\le168\log(2r)$ for any two support elements. It assumes $N,T\ge1$, $\epsilon\ge0$, $N\epsilon t\le1$, $r\ge2$, at most $r$ positive masses and each positive mass at least $(2r)^{-2}$.
* `Minimum.support_bounds` specializes these two estimates to $L\ge1000$, $t\le L$, and $\epsilon=L^{-10}$. Under the same scale assumptions, $r\ge2$, support size at most $r$ and $\log(2r)\le L$, `Minimum.entropy_top` gives $H(q)\le L^{12}$. `Minimum.entropy_outer` gives $H(q_*)\le L^{29}$ when $T\le 2L^{16}$. These entropy bounds need no lower bound on the positive masses.

## Proof map

`Basic` proves contraction of the translation cost under additional convolution. `Trial` uses the finite positive geometric construction from `LogRank.Heat.Construct` with the uniform law on the positive support. This gives entropy at most $\log r+6$ and individual costs at most $\log(2r)$. The additive slack in entropy suffices for the displayed potential bound.

`Floor` proves a uniform positive floor on each potential sublevel. The initial dyadic term bounds the divergence along every generator. A lower bound on one mass then propagates along generators, sums and inverses. At least one mass is at least the reciprocal of the group size. `Raw` and `Minimum` use continuity on a compact box of positive masses with sum one. This avoids evaluating a divergent KL expression at the boundary of the probability simplex.

`Motion`, `Ratio`, `Derivative` and `Stationarity` differentiate along the two-sided local path $w+s(w^b-w)$. At time $m$ the derivative is $m((w^{*m})^b-w^{*m})$. `Pointwise` applies Jensen to $\phi(x)=e^x-1-x$ first over the noise and then over dyadic scales.

`Charge` and `Bounds` isolate the initial term of the stationarity identity. The inequality $e^x\le2(\phi(x)+1)$ controls the likelihood ratio directly. With both translation directions equal to $a$, its mean is at least $e^{D(w,a)}$ by a change of variables and Jensen. This proof works without the relation $a+a=0$.
