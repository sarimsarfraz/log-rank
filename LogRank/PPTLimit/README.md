# Passing to arbitrary message states and label laws

[Spec](Spec.lean) states the positive-data hypothesis `PositiveUniversal`.
[Main](Main.lean) proves `limit_universal`, removing all three positivity
conditions and the extra information cost δ.

1. [Smooth](Smooth.lean) mixes each message with a fixed positive definite
   state, using mixing weight 1/(n+1). Concavity of entropy and the
   upper bound for the entropy of a mixture show that the Holevo
   information increases by at most the entropy of the mixing coin.
   This upper bound tends to zero.
2. [Full](Full.lean) first treats a law with positive mass everywhere.
   For each n, apply the positive-data result with the smoothed first
   encoder and δ = 1/(n+1). Compactness supplies a subsequence of the
   resulting probability tables. This selection happens **before** the
   second encoder and test are chosen. [Score](Score.lean) passes each
   inequality to that same limit, smoothing any given second encoder
   along the selected subsequence.
3. [Support](Support.lean) restricts an arbitrary law to its positive
   support. Extending the table by zero preserves the marginals,
   symmetry, mutual information and tested expectations.

[Start](Start.lean) constructs a positive definite initial state with
prescribed label probabilities and entropy at most δ. The starting pure
state has amplitudes √μ. Mixing with the diagonal state of the same
probabilities preserves those probabilities exactly.

[Product](Product.lean) chooses m as the maximum of 1 and
⌈2χ(σ)/ε²⌉. The inequalities m ≥ 2χ(σ)/ε² and m−1 ≤ 2χ(σ)/ε² give
error at most ε and information cost at most χ(ρ)χ(σ)/ε², including
χ(σ) = 0. The dimension bound follows from χ(σ) ≤ log dim(σ).
