# The five estimates used by the model

[all_estimates](Complete.lean) proves that a single triple α, C, L
satisfies [Estimates](../ScaleCuts/Pencils.lean). It applies the
[quantitative reduction](Main.lean) to [both transfer theorems](../ScaleTransfer/README.md).
Four statements concern pencils of linear maps. The fifth is
[Extract](../ScaleCuts/Spec.lean), the correlation estimate needed
after subtracting the contribution of each single high position.

## Quantifiers in extraction

For each input law and family meeting the regularity and size conditions,
the output includes one new law and **one real input** u′. There are also
complex product vectors indexed by the labels. Their averages obey stability
on all further permitted laws. The mean in the conclusion is evaluated
using the original coefficient. The proof allows an admissible u′ with
probability zero under the original law.

1. [The weighted cuts](../ScaleWeight/README.md) leave a signal of at
   least 3τ/4. [Combining the tests](../ScaleAssemble/Gauge.lean)
   costs at most the sum of their list sizes. [Conditioning](../ScaleAssemble/Condition.lean)
   keeps the tests and a pairing of magnitude at least τ/2.
2. [Joining the families](../ScaleJoin/Main.lean) lets the transfer
   treat low and high factors as one product. The gauge on the low
   product is imposed on the resulting complex witnesses.
3. [Four phases](../ScaleAssemble/Phase.lean) suffice because a complex
   number of modulus greater than 6d has a signed real or imaginary
   part greater than 3d. The [last change of law](../ScaleAssemble/Finish.lean)
   regularizes all complex complementary products on the same support.
   [Recovery](../ScaleAssemble/Recovery.lean) costs at most d in total.

## Numerical choices

For input norm bound R, threshold τ, exponent ξ, dimension parameter D
and p low and q high positions, [the target](Data.lean) is

    d = τ (τ/R)^ξ exp(−C(D+p+q+1)/ξ).

Take κ = d/(100(q+1)) and Q = 2(q+1)(R/κ)^5.
[Enlargement](Enlarge.lean) bounds the residual and the new tests.
[The precision calculation](Accuracy.lean) shows that applying transfer
with Q, τ/2 and ξ/1000 gives a lower bound of at least 6d. It uses
C ≥ 10000(1+A/base) for transfer constant A. Here base = 1/10000.

[Growth](Growth.lean) proves a polynomial threshold for log K with
a fixed exponent. [The likelihood calculation](Rates.lean) adds the
conditioning costs and the cost of regularizing the products.
[Margins](Margins.lean) supplies these inequalities to the
[fixed-parameter theorem](../ScaleAssemble/Point.lean).
[Extraction](Extract.lean) then holds for every sufficiently large
natural exponent L. This order of choices allows the four
[pencil estimates](../ScaleCuts/Consequences.lean) to share the constants.
