module
public import LogRank.TangentStates.Spec

/-! Numerical requirements of the two-state test. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

/-- Γ is the trace inflation, K the price of selecting a balanced law.
The single-pair test is amplified n times and the entropy sum has J terms. -/
structure Plan (k R M α : ℝ) (m : ℕ) where
  K : ℝ
  Γ : ℝ
  τ : ℝ
  ε : ℝ
  δ : ℝ
  r : ℝ
  n : ℕ
  J : ℕ
  hp : 0 < K
  hg : 0 < Γ
  ht : 0 < τ
  he : 0 < ε
  he' : ε ≤ 1
  hd : 0 < δ
  hr : 0 < r
  hn : 0 < n
  hn' : 64 ≤ (n:ℝ)*τ^2
  signal : 3*τ ≤ M^(-α)
  cost : 1/M ≤ τ*r
  shift : 2/Γ + δ + δ ≤ τ^2/8
  error : 2 * exp (-1*k*δ^2) ≤ δ * (τ * exp (-(K*R)))
  reference : 2 * (Γ * (n * r)) + 2 * ((1 + log 2 - ((2*(m*n))^J:ℕ) * log ε)/K) <
    ε * (τ^2/4)
  excess : 5 * R < (J:ℝ) * ((3/4)*(-log ε) - 2 * log 2)

end LogRank.TangentStates
