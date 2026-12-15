# Overlap and metric descent

`LogRank.SongZhang.Gram.overlap : Overlap` proves the interface in
`LogRank/SongZhang/OverlapSpec.lean` with constant 10⁹. The interface
specifies the transport hypothesis, the stopping condition, the Gaussian
posterior and the metric update. This is a one-step estimate used in the
local-to-global rectangle argument of [Song and Zhang, Lemmas 3.10–3.11](https://hexagonmath.org/pdf/2612.01226v1).
The proof uses the following finite trace potential.

## Scales

Write d for the dimension, L for the least integer with 2ᴸ ≥ 4d,
sⱼ = (16d)⁻² 64⁻ʲ, aⱼ = t(2 − j/L), and M = 8L + 8.
For a positive definite current metric D and row i put

    Bᵢⱼ = Jᵢ(aⱼ) D⁻¹ᐟ²
    Aᵢⱼ = Bᵢⱼᵀ Bᵢⱼ
    P(s,A) = (sI + A)⁻¹ A
    rⱼ = Eᵢ tr P(sⱼ,Aᵢⱼ).

At each level j the potential counts the expected traces of
P(2ᵐsⱼ,Aᵢⱼ) for 0 ≤ m ≤ M, counting the last twice. Sum these with
weights 2⁻ʲ over j from 0 to L. The definition in Lean uses the
equivalent output-space formula with J D⁻¹ Jᵀ.

Let R be the maximum of 2⁻ʲ rⱼ. The potential is at most
(L+1)(M+2)R. If the stopping condition fails, r₀ > 1/4 since trace at
most 1/2 implies every eigenvalue of Aᵢ₀ is at most s₀. At the last
level 2⁻ᴸ rᴸ ≤ d 2⁻ᴸ ≤ 1/4. Hence any maximizing j has j < L
and rⱼ₊₁ ≤ 2 rⱼ.

## Overlap

At this j write P and Q for the block diagonal matrices of the two
successive effects. Write S for the positive square root of the
Gaussian sampling matrix tensored with the identity. Define U in
the first block basis by the effect at threshold sⱼ/2. Let Z = UᵀU.
Here 0 ≤ Z ≤ P ≤ Q ≤ I, and the pointwise scalar inequalities give
5P ≤ 4Z + Q. In particular tr(Z S²) ≥ 3 rⱼ / 4.

Form V by stacking square roots of I−Q and Q−Z. The polar factor of
U S Vᵀ gives a contraction H witnessing

    2 ‖U S Vᵀ‖²_HS ≤ tr(U S² Vᵀ H).

The Q−Z piece costs at most tr(Q S²)/2 ≤ rⱼ. For the I−Q piece the
transport identity gives a product whose two squared Hilbert–Schmidt
norms are bounded by 4 rⱼ/sⱼ and sⱼ rⱼ/32. Weighted Young's
inequality costs at most 3 rⱼ/8. Subtracting half of the total gives

    tr(P S Q S) ≥ tr(Z S Z S) ≥ rⱼ/16.

By the block trace formula this is the expected trace product under
the square root coupling.

## Decrease

The metric update adds Jₓ(t)ᵀ Jₓ(t)/sᴸ. In normalized coordinates the
relative inverse decrease Θ is the corresponding ridge effect, and
Θ dominates Qₓ. The inverse variational formula bounds the trace drop
at a given s below by tr(P(s,A)(I−P(s,A)) Θ). The scalar inequalities

    P(s,A)(I−P(s,A)) ≥ P(s,A) − P(2s,A)
    2P(s,A)(I−P(s,A)) ≥ P(s,A)   when A ≤ sI

telescope along the inner grid. Its last threshold is at least four,
which bounds every A under the transport and metric hypotheses.
This gives a drop at least R/16 after averaging and applying the
overlap estimate. The explicit bounds on L and M imply the claimed
relative decrease.

## Files

* `Polar` proves the rectangular trace inequality and its two-block consequence.
* `Blocks` identifies product matrices with coupled averages.
* `Effect` and `Lift` prove the scalar estimates and the two-level overlap.
* `Metric` and `Drop` prove the dyadic trace decrease.
* `Scales` and `Potential` prove the scale, cost, and stopping bounds.
* `LogRank/SongOverlap.lean` assembles the displayed theorem.

`lake build LogRank.SongOverlap` succeeds and
`#print axioms LogRank.SongZhang.Gram.overlap` reports only
`propext`, `Classical.choice`, and `Quot.sound`.
