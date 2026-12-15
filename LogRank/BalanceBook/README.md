# Keeping short lists after the change of measure

Write p for the original law and μ for the law given by
[Balance.factor](../Balance/Factor.lean). For a pair i = (a,b), put
Pᵢ = p(a)p(b), qᵢ = √(μ(a)μ(b)), and let uᵢ be the product of the two
unit coefficient functions. Norms in this directory are normalized L²
norms on a finite set. The product has norm one when the corresponding
tensor product is irreducible.

1. Use [MarkedRows.pair_list](../MarkedRows/PairList.lean) under p. For
   each sum retain only listed pairs of positive weight with irreducible
   product. The probability of all exclusions is at most
   3 K^(−1/100) + K^(−400).
2. On each remaining list B, drop the entire list if
   ‖∑ᵢ∈B Pᵢ uᵢ‖ > exp(−100 D) ∑ᵢ∈B Pᵢ. The triangle inequality bounds
   the total residual before this step by the full convolution norm plus
   the previously excluded probability. [Prune](Prune.lean) and
   [Payment](Payment.lean) charge the new exclusions under p. The
   likelihood ratio of the two pair laws is at most exp(2L), so the
   total missed probability under μ is at most exp(−5L).
3. Each retained sum h has a common nonnegative scalar V(h). The triangle
   inequality gives an upper bound on ‖∑ᵢ∈B qᵢ uᵢ‖ by
   exp(−100 D) ∑ᵢ∈B qᵢ + 2 ∑ᵢ∈B |qᵢ − Pᵢ V(h)|.
   Apply Cauchy–Schwarz in [Energy](Energy.lean) and sum over h.
   The cost depends only on the size of a list of pairs. The error from
   the scalar approximation contributes at most 8 exp(D) exp(−190 D).

[Book](Book.lean) combines these estimates. In particular, the likelihood
ratio is never used as a bound on the new norm of a cancelling sum.
