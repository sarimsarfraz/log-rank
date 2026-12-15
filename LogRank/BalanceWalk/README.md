# Discrete balancing on a finite commutative monoid

The public module `LogRank.BalanceWalk` proves three results in
`LogRank.Balance`. The field and mixture law are defined in
`LogRank.Balance.Fields`.

* `field_le` bounds the field at a supported letter a by −log θ(a).
* `field_lower` bounds the original law's mean field below by its entropy
  minus L/2, given the one-letter conditional entropy bound and decoder
  for the mixed walk.
* `amplitudes` constructs one nonnegative function V of the sum. Given
  the balancing equation for μ relative to p and the stated normalization
  and decoder bounds, it proves

      ∑ₐ,ᵦ (√(μ(a)μ(b)) − p(a)p(b)V(a+b))² ≤ exp(−190D).

## Insertion divergence

Write Wᵢ for the law of i independent θ-letters and Wᵢᵃ for its translate
by a. Use dᵢ(a) = KL(Wᵢᵃ ‖ Wᵢ₊₁) and jᵢ(h) = KL(Wᵢʰ ‖ Wᵢ₊₂).
The extra time in each denominator keeps the logarithms finite on support
even if a shift reaches a new element.

For fixed a,b write r = Wᵢᵃ⁺ᵇ, u = Wᵢ₊₁ᵃ, v = Wᵢ₊₁ᵇ, w = Wᵢ₊₂ and
Δ = jᵢ(a+b) − dᵢ(a) − dᵢ(b). Translating by the other letter contracts
relative entropy, so

    Δ ≤ KL(r‖w) − KL(r‖u) − KL(r‖v) ≤ log ∑ₓ u(x)v(x)/w(x).

The last inequality is the finite log-sum inequality with reference
mass uv/w. Ratios at zeros contribute zero. As a,b vary independently
with law θ, the expectation of the sum on the right is at most one.

The relative entropy chain rule followed by joint convexity gives
E jᵢ(a+b) ≥ 2 E dᵢ₊₁(a). Hence for φ(z) = exp z − 1 − z,

    E φ(Δ) ≤ 2 (E dᵢ − E dᵢ₊₁).

Averaging over 0 ≤ i < N, using Jensen and telescoping, yields
`BalanceWalk.additivity`. The expected φ of the averaged defect is at
most 2H(θ)/N. This part uses no decoder.

## Irreversible translations

The field is the average of dᵢ(a) minus the erased entropy
H(Wᵢ) − H(Wᵢᵃ). The expectation of dᵢ equals H(θ) minus the conditional
entropy of one letter given the total. For the erased term,
`entropy_decoder` compares the source law with the decoded law plus γ
times the uniform law on the source support. If the error is e, the
entropy loss is at most γ + e(log |support| − log γ). For Wᵢ the log
support is at most i times the log support of θ. This yields the lower
field estimate since p ≤ 2θ.

## Square-root coefficients

Take V(h) = exp(avgᵢ jᵢ(h)/2)/Z. The proposed amplitude is the balanced
amplitude times exp((x+z)/2), where x is the total average erased
entropy of the two letters and z the average defect. At x ≤ 1 undoing
the erased term costs a factor of at most two. At x ≥ 1 the two-letter
pointwise insertion bound controls the entire proposed amplitude.
This splits the error in `BalanceWalk.comparison` into

    64 H(θ)/N + 80 exp(L) Eθ[average erased entropy].

Only the second term incurs the large factor exp(L). With the
parameters of `amplitudes`, each term is at most exp(−190D)/2.
