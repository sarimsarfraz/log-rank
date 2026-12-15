# Many summands with a fixed total

Import `LogRank.ParkMany.Main` and open `LogRank.Park.Many`. Let $I$
index $n\ge1$ ordered summands in a finite abelian group of exponent two.
For the dyadic price $d$ of a strictly positive law $w$, put

$$
 M_n(h)=\sum_{\sum_i a_i=h}\exp\left(d_h-\sum_i d_{a_i}\right).
$$

This is `mass w N I h`. It counts every ordered tuple, allowing repeated
entries and zeros.

## Numerical conclusions

Under the regularity and entropy assumptions in [Bound](Bound.lean),
for $1000\le L$ and $n\le L$, `bound` gives

$$
 M_n(h)\le \exp\left(\frac{10n^3}{L^4}+
 (\lceil\log_2 n\rceil+1)\frac{D_w(h)}{N}\right).
$$

The divergence term vanishes at total zero. The tuple with every entry
zero has weight one. The sum of the other weights is at most $20n^3/L^4$
by `off_zero`. The theorem `zero_bound` in [Main](Main.lean) gives
$M_n(0)\le e$ directly as a sum of products of $\exp(-d_a)$.

## Why the divergence cost is logarithmic

Take any law on tuples with fixed total $h$. Mark each coordinate with
fresh noise $Y$. [Channel](Channel.lean) splits the total divergence into
the information in the marks and a residual divergence. Projecting the
marks onto their sum leaves the divergence for the shift $h$ of the
$n$-step noise law.

[Split](Split.lean) controls the remaining uncertainty of each individual
signal. For the selected coordinate, keep its mark and the sum of the
other marks, translating the latter by $h$. Both observations have the
same signal because the group has exponent two. Their noises are
independent, one with length one and the other with length $n-1$.
Adding independent noise of lengths $n-1$ and one produces two observations
with common noise law $Y^{*n}$. This argument includes $n=1$.

At the dyadic time $2^i$, the residual divergence is measured at time
$n2^i$. Increasing that time to $2^{i+\lceil\log_2 n\rceil}$ decreases the
divergence. [Telescope](Telescope.lean) shifts the sum over scales by
$\lceil\log_2 n\rceil$ places. Only that many initial terms need the
bound $D_w(h)$.

## Removing the input entropy

[Coordinate](Coordinate.lean) uses the fixed total to reconstruct any
one coordinate from all the others. If $S$ is the sum of the marginal
entropies and $H$ the joint entropy, this gives $nH+S\le nS$.
[Absorb](Absorb.lean) combines the saving with the single-coordinate
price bound. It controls even a loss of the form
$\varepsilon+\theta H(X)$ for an arbitrary marginal law $X$.

[Fiber](Fiber.lean) applies the variational inequality to get the full
fiber estimate. The theorem `restricted` also treats any prescribed
support and separate loss bounds at each scale.
[Rate](Rate.lean) takes $\lfloor L^{16}/n\rfloor$ steps of the padded
noise. This fits within the terminal walk tested by `Dyadic.Regular`
and gives $\varepsilon=5/L^{11}$ and $\theta=5n/L^{16}$.
