# A normalizer bound from centered moments

[The main theorem](Main.lean) resolves the small-normalizer case for
the [dyadic minimizer](../DyadicPrice/README.md). Under the regularity
and numerical assumptions of that construction, a **nonconstant** sign
of sparsity at most r satisfies

$$
                    \frac1Z \le \frac{170\log(2r)}{L}.
$$

The bound uses the true sparsity only through an upper bound r ≥ 2.
In particular if Z ≤ 2 and L > 340 log(2r) then the sign is exactly
constant. Both conclusions concern the sign on the group where the
minimizing law passes the two subgroup tests. In the application this
is the restricted sign.

## Proof

Write c for its Walsh coefficients, d for the price, v(a) = exp(−d(a)),
and c′, v′ for these arrays with their zero entries removed. Use
convolution powers without normalization.

1. For each integer n with 1 ≤ n ≤ L, [the many-input estimate](../ParkMany/README.md)
   gives v^{∗n}(0) ≤ e. It uses full fibers with zero letters allowed.
2. Since v(0) = 1, the [block argument](Blocks.lean) gives
   bᵐ (v′)^{∗m}(0) ≤ v^{∗mb}(0). Among words of length mb, keep exactly
   one nonzero letter in each block of length b. This gives b choices
   per block without changing the total or the weight. [Power](Power.lean)
   and [Blocks](Blocks.lean) prove the count by recurrence.
3. [Weighted Cauchy–Schwarz](Compare.lean) bounds
   ((c′)^{∗m}(0))² by Zᵐ (v′)^{∗m}(0), since Z = ∑ c(a)² exp(d(a)).
4. Put u = c(0). The identity c ∗ c = δ₀ gives an [exact formula](Planes.lean)

$$
 (c')^{*m}(0) =
 \frac{(1-u)^m(1+u)+(-1-u)^m(1-u)}2 .
$$

   For even m this is at least (1 − u²)/4. A nonconstant sign has
   a nonzero frequency in its support. [The spectral floor](Walsh.lean)
   shows that 1 − u² is at least 1/(2r)².
5. [Numbers](Numbers.lean) takes m = 2⌈3 log(2r)⌉, so the squared moment
   is at least 4^−m. Hence b ≤ 16 Z whenever b is a positive integer with
   mb ≤ L. Taking b = ⌊L/m⌋ and using Z ≥ 1 proves the stated bound.
   The zero-block case is covered separately.

## Conditional step to a parity tree

[Endpoint](Endpoint.lean) uses a second argument. Let
B = exp(1 + 336 log(2r)/log L). For the [two crossed-kernel tests](../DyadicCND/README.md),
the signed square implies 1 − 1/Z² ≤ 28B/L⁴.
For L ≥ 1000 with L ≥ 340 log(2r) and (log L)² ≥ 672 log(2r) we have
B ≤ L. The resulting strict inequality 1/Z > 1/2 proves constancy.
A price of negative type satisfies both tests.

[Reduction](Reduction.lean) makes the outstanding hypothesis explicit.
If the two tests hold for all the specified regular minimizers at
L = 1000 exp(√(672 log(2r))), the [constant-coset argument](../DyadicTree/README.md)
would give parity depth at most exp(C √log(2r)).
The normalizer bound is unconditional under its stated minimizer
hypotheses. This last parity-depth bound is conditional.
