# Finite verification with unentangled proofs

Import `LogRank.PPTVerifier.Complete`. The namespace `LogRank.PPT.Verifier` contains the finite simulation for a fixed family of proof registers. [Complete](Complete.lean) supplies [the proved approximation](../PPTMulti/Main.lean) to the general reductions in [Main](Main.lean).

## Statement

Let n be the number of proofs, let dⱼ be the dimension of proof j, and let Δ be positive. `single_proof` chooses one width t for all verifiers on the same registers. The number k of slots in each group satisfies

    r = 1024 n (∑ⱼ log(2dⱼ)) / Δ²
    r ≤ k = 2ᵗ ≤ 1 + 2r.

The original proof space `Proofs B` has one site in each group and a one-dimensional spectator. `Slots B t` has k sites per group. The condition `Measurement M` requires both M and its complement to remain positive under partial transposition of every subset of proofs.

The theorem `midpoint` takes accepting and soundness thresholds c and s with s < c. A product proof accepted with probability at least c yields a repeated proof accepted with probability at least c. If every product proof has acceptance at most s, every joint submission has acceptance at most (c+s)/2. This leaves half of the original gap.

## Sampling and implementation

* `address_val` states the binary address formula. `pick` is an equivalence from independent blocks of t bits to ordered choices of one slot in every group. `independent` proves the factorization of expectations for these choices.
* `select` discards the unchosen slots. `accept` averages the original measurement over the uniform random choices. `binary` and `implements` prove that the resulting operator `combined t M` and its complement are positive and that its Born rule equals this average.
* `select_repeat` proves equality of the retained state with the original product for every coin string. `completeness` gives equality of acceptance probabilities.
* `selected_state` shows that the random marginal of any submission equals a fixed marginal after independent symmetrization of the groups. `mixture` applies the approximation theorem once to obtain a single mixture for all allowed measurements. The centered test 2M−I has contraction norm at most one after every partial transpose. Converting its score back to an acceptance probability halves the error. `soundness` uses convexity to extend the product bound to this mixture.

## Finite resource bounds

For dⱼ = 2^qⱼ, put L = ∑ⱼ qⱼ. If p is a natural number with pΔ ≥ 1, `qubits` gives k ≤ 1 + 2048 n (n+L) p². The original proof space has dimension 2^L, the new one has dimension 2^(kL), and the random choices require tn unbiased bits. The theorem also bounds kL and tn by polynomials in n, L and p.

The result concerns finite states, measurements, random choices and register dimensions. Circuit generation and complexity-class definitions lie outside its scope.
