# The cost of positive Walsh coefficients

Import `LogRank.DyadicApprox.Main` and open `LogRank.Dyadic`. These estimates need no sign assumption on the Walsh coefficients of the price. They quantify how badly negative type must fail if a signed square is small.

Write $d=$ `price w N`, $\mu=$ `tilt p w N` and $\Delta=$ `defect p w N`. For a nontrivial binary character $\chi$ let $c_\chi=\max(\widehat d(\chi),0)$ and $H_\chi=\{a:\chi(a)=-1\}$. Put $\rho(a,b)=\sum_{\chi:a,b\in H_\chi} c_\chi$. The three quantities in [Clip](Clip.lean) are

$$
\text{priceMass}=\sum_\chi c_\chi,\qquad
\text{activeMass}=\sum_\chi c_\chi\mu(H_\chi)^2,\qquad
\text{priceLoss}=\mathbb E_{\mu\otimes\mu}(1-e^{-4\rho(a,b)})^2.
$$

For a Boolean function on a finite binary group, assume the sum of $k(a,t-a)^2$ over the full group is at most $B>0$ at every sum $t$ of two positive frequencies. Then $1-Z^{-2}$ is at most $4B\sqrt{\Delta}$ plus one of the following terms.

* `signed_price_loss` gives $2B\sqrt{\text{priceLoss}}$.
* `signed_active` gives $4B\sqrt{\text{activeMass}}$.
* `signed_approx` gives $8B\,\text{priceMass}$.

The `_scale` forms replace $4B\sqrt{\Delta}$ by $28B/L^4$ under the same hypotheses as [DyadicCND](../DyadicCND/README.md). The theorem `approximate_cross` works for any real $u$ with $u_a^2=\mu_a$, replacing $Z^{-2}$ by the squared norm of its weighted convolution square.

## Proof

The corrected price $d'=d+\sum c_\chi(1-\chi)$ is of negative type and has weights $k'(a,b)=k(a,b)e^{-2\rho(a,b)}$. Use its positive crossed form to obtain the unit lower bound from [Gate](Gate.lean). The original weights dominate the corrected ones. For two supported decompositions of the same total, write $x,y$ for the original weights, $r,t$ for their losses $1-e^{-4\rho}$ and $z$ for the corrected crossed weight. Then $(xy)^2(1-r)(1-t)\le z^2\le1$. The scalar comparison in [Scalar](Scalar.lean) charges an extra $xy(r+t)$ relative to the exact negative type argument. [Penalty](Penalty.lean) sums this term using Cauchy–Schwarz and the weighted convolution estimate. Finally $\mathbb E\rho=\text{activeMass}$ and $0\le\rho\le\text{priceMass}$ give both simpler bounds.
