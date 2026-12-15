# Signed truncation on short lists

Import `LogRank.DyadicSquare.Main` and open `LogRank.Dyadic`. This part of the proof takes a bound on the sums of squared weights as an input. Its conclusions are uniform in the dimension and the number of frequencies.

## Estimates

For $S=\{a:p_a>0\}$ let $B>0$ bound the sum of $k(x,h-x)^2$ over all $x$ for each $h\in S+S$. The weaker hypothesis `SplitBound p w N B` restricts the sum to $x,h-x\in S$ and requires the bound for every $h$. The theorem `splitBound_of_full` passes from the first hypothesis to the second.

* `weighted_square` proves equation (6) with factor $B$ for every real array supported on $S^2$. Its support-restricted forms are `weighted_masked` and `SplitBound.weighted`. The theorem `weighted_array` also allows arbitrary real weights in place of $k$.
* `SplitBound.scaled` handles products $u_a u_b C(a,b)$ with arbitrary real factors $C$ when $u_a^2=\mu_a$ is the tilted law. The squared error is at most $B\mathbb E_{\mu\otimes\mu}C^2$. The estimates `SplitBound.removed` and `SplitBound.omission` give the bound $B\,\text{pairMass}(\mu,R)$ for any removed relation $R$.
* `signed_omission` and `SplitBound.signed_omission` use the exact square from [DyadicRestrict](../DyadicRestrict/Square.lean) for a Boolean function on a finite binary group. The target at total $h$ is $\mathbf1_{h=0}/Z$.
* `shortList p w N h` keeps the supported decompositions with $|k-1|\le 1/2$. Its cardinality is at most $4B$ by `SplitBound.short_card`.
* `signed_truncation` and `SplitBound.signed_truncation` give the list length, a removed mass at most $192/L^8$ and total squared error at most $192B/L^8$ when summing **unweighted** signed products over the retained lists. The theorem `signed_truncation_sum` states the last estimate using just the threshold $|k-1|\le1/2$ inside the sum, since products outside the support vanish.

The last three signed estimates use a Boolean function of sparsity at most $r\ge2$, a minimizer from [DyadicNoise](../DyadicNoise/README.md) with $\epsilon=L^{-10}$, $N,T\ge1$, $L\ge\max(1000,\log(2r))$ and $2^{N-1}\le L$. They do not require a separate regularity hypothesis once the fiber bound is given.

## Error calculation

[Truncate](Truncate.lean) replaces both the deletion and the change of weight by one multiplier. For the scalar weight $x$ define $c(x)=(1-x)/x$ if $|x-1|\le 1/2$ and $c(x)=-1$ otherwise. Then $xc(x)=\mathbf1_{|x-1|\le1/2}-x$ and $c(x)^2\le4(x-1)^2$. The scaled estimate bounds the entire error by $4B\mathbb E_{\mu\otimes\mu}(k-1)^2$. [Loss](Loss.lean) uses stationarity and the support cost bound to show that the expectation is at most $48/L^8$.
