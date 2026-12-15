# A finite walk for quantitative folding

Import `LogRank.Heat` and open `LogRank.Entropy`, `LogRank.Entropy.Law`
and `LogRank.Heat`. The reference law is an arbitrary `η : Law G` on
a finite abelian group. The walk does not require symmetry or generation
by the support. All logarithms in the estimates are natural.

## Discrete replacement for the Poisson process

Choose `W := kernel η`. Its step law τ is strictly positive.
It satisfies τ(0) ≥ 1/4, η ≤ 8τ, η ∗ τ ≤ 2τ and H(τ) ≤ H(η)+6.
In `Construct.lean` a short-entropy positive smoothing d of the point
mass at zero is the initial iterate. Each subsequent iterate is the
half mixture of d and η convolved with its predecessor. Successive
differences are bounded above pointwise by 2^(-n). Stop at any n with
2^(-n) ≤ min d. This gives the asserted convolution bound exactly.

Write pₜ for `W.p t`, the t-fold convolution power of τ, and Dₜ(h)
for `W.D t h`, the divergence of pₜ shifted by h against pₜ.
For t ≥ 1 and rₜ(q)=pₜ(q)/pₜ(q+h), use the ratio
R = rₜ₊₁(q+x)/rₜ(q) for independent q ∼ pₜ and x ∼ τ.
The ratio has expectation one, so the exact one-step divergence drop
is the expectation of R−1−log R. Compare the log ratios for a step
from q to q+x and a zero step from q+x. This bounds the additivity
error at h and x under the reference law η. The two changes of law
use η ≤ 8τ, η ∗ pₜ ≤ 2pₜ and τ(0) ≥ 1/4.

A `Grid` T samples t = 2^j (A+i) uniformly over j < L and i < A.
All LA times are distinct, bounding the mean single-step drop by
D₁(h)/(LA). At a fixed i the change from t to mt telescopes across
at most ceil(log₂ m) scales. `good_grid` selects parameters given
K ≥ 1 and log K ≥ 30. The times lie between K^(1/5)/2 and K^(2/5).
The scale loss for m is at most 6 log(2m) / log K, and
`Grid.Good.err_small` bounds the additivity error by
192 sqrt(b) / K^(1/10) if D₁(h) ≤ b log K and 12 b ≤ K^(1/5).

## Correspondence with the quantitative draft

The following theorems are in `LogRank.Heat.Kernel`.
Equation numbers refer to the section on noise estimates in
`fourier/compressed.md`.

| Draft | Lean theorem | Estimate |
| --- | --- | --- |
| (3) | `word` | Each letter of a word costs log(2/η(a)). |
| (4) | `dissipation` | Exact finite one-step identity. |
| (5) | `additivity` | Mean error ≤ 16(2√u+u), u=D₁(h)/(LA). |
| (6) | `telescoping` | For 1 ≤ m ≤ 2^r the loss is ≤ rD₁(h)/L. |
| (7) | `actual_additivity` | The pointwise density cap multiplies the product-law bound. |
| (8) | `word_bound` | The logarithmic contribution is m log(2M) plus the sum of log support sizes and log density cap. |
| (9) | `noiseInfo_le` | Fixed-time comparison for arbitrary dependent coordinates. |
| (7)–(9) | `noiseInfo_bound` | Combined numerical information bound on a finite experiment. |

`μ.push Y` is the distribution of a tuple Y on a finite experiment
μ. For a family p of reference laws, `tensor p` is their independent
product, allowing different alphabets. A map zᵢ sends each letter to G.
The hypothesis on each projected law is (pᵢ pushed by zᵢ) ≤ Mη.
`fixesSum` need only hold on the support of the experiment.

`posterior μ F x` is the law conditioned on the observed fiber through x.
`condH μ F Z` and `truncH μ F Z L` use the realized probability of Z
on that fiber. `info μ F K` is the conditional mutual information with
a channel K, and `noiseInfo μ F Z w` specializes it to independent
additive noise of law w on each coordinate.

## From information to short observations

[Weak](Weak.lean) combines the upper bound and
`Kernel.truncH_le_info`. [Short](Short.lean) conditions on the visible
slots and uses an oriented noise law for the others. The support of the
noise lies in the union of the original support and its negative. The
coset hypothesis applies only to differences from the original support.
The result `Heat.short_bound` also handles an empty observation.
See the [quantitative argument](../Stretched/README.md) for its use.
