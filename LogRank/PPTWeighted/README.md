# Directional second moments

Import `LogRank.PPTWeighted.Main`. The theorem
`LogRank.PPT.directional_universal : DirectionalUniversal` fixes a
symmetric coupling after seeing the finite law μ, the first encoder ρ
and the integer m ≥ 1. The same table then works for every finite
second encoder σ, Hermitian test T and nonnegative number B satisfying
`Directional μ ρ σ T B`.

The information cost is at most (m − 1) χ(ρ) / 2 nats. The change in
the expected score is at most B √(2 χ(σ) / m). To qualify, B² must
bound the mean score of T² against every conditional ensemble with
mean equal to the mean of σ. The second requirement uses the square
of the partial transpose and the transposed mean. These requirements
apply separately even if T is unchanged by partial transposition.

* `Action` moves the Hermitian test to the reference array in the
  Cauchy–Schwarz inequality. Its squared norm is the pairing with T².
* `Barrier` and `Certificate` allow squared moments up to C + U |z|²
  on the strip boundary. The analytic penalty uses r = z − z² and
  r² + r, whose real parts dominate |z|² and |z|⁴ respectively.
  The derivative charges C + U. Here U can be zero.
* `Local` and `Left` construct the normalized block states after the
  rotation and check their traces and mean. `Right` uses the row
  conditionals of the reflected array and transposes the second state.
* `Control` and `Walk` apply the same choices of tables to all tests.
  The cost and the entropy potential telescope along the finite
  sequence of appended messages.
* `Convergence`, `Compact`, `Path` and `Directional` pass to the limit
  in the two encoders. The compact subsequence of tables precedes the
  choice of σ. A separate compactness argument for state factors
  passes both prescribed-mean tests with arbitrarily small slack.
  `Main` extends the coupling by zero outside the label support.
