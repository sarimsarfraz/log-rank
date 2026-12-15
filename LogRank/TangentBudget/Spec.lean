module

public import LogRank.TangentBudget.Curve
public import LogRank.TangentCoarse.Spec

/-!
# Numerical hypotheses for tangent blocks
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open TangentCoarse (rate levels)

/-- One schedule is used for every prefix and every possible mark. -/
structure Plan where
  n : ℕ
  N : ℕ
  T : ℕ
  m₀ : ℕ
  D₀ : ℝ
  G : ℝ
  G₀ : ℝ
  H : ℝ
  R : ℝ
  w : ℝ
  h : ℝ
  σ : ℝ
  δ : ℝ
  η : ℝ
  ζ : ℝ
  ε₁ : ℝ
  εcov : ℝ
  ε : ℝ

namespace Plan
variable (p : Plan)

def s : ℝ := p.h/p.T
def C₃ : ℝ := (100*((p.n:ℝ)+1)*2^p.n*p.G)^20
def err : ℝ := (p.m₀:ℝ)^(-0.4:ℝ) + p.ε₁^2 + p.s

/-- Squared coefficient bounds at prefix l and grade j. -/
def a (l j : ℕ) : ℝ := 4*curve (p.s*p.G^2) l j

/-- Squared projected product bounds at prefix l and grade k. -/
def b (l k : ℕ) : ℝ :=
  forced (p.s*p.C₃) (p.s*p.C₃*p.H^4*p.err) l k

/-- Degrees and tolerances that may occur in a single coarse test. -/
def possible (B : ℕ) (m : ℕ) : Prop :=
  p.m₀ ≤ m ∧ (m:ℝ) ≤ (p.m₀:ℝ)^(TangentCoarse.ratio p.D₀ ^ B)

end Plan

/-- The comparison constants are C₀,L₀. The coarse search constants are
C,L,B,U. Regularization uses the exponent J. -/
structure Checks (p : Plan) (K C₀ C : ℝ) (D L₀ L B U J : ℕ) : Prop where
  n_eq : p.n = 2000*(D+1)
  D₀_eq : p.D₀ = 20*((D:ℝ)+1)
  N_pos : 1 ≤ p.N
  T_pos : 1 ≤ p.T
  m₀_pos : 1 ≤ p.m₀
  H_ge : 2 ≤ p.H
  G_ge : 1 ≤ p.G
  G₀_ge : 1 ≤ p.G₀
  h_ge : 1 ≤ p.h
  h_le : p.h ≤ p.T
  R_ge : 1 ≤ p.R
  w_pos : 0 < p.w
  w_le : p.w ≤ 1
  δ_pos : 0 < p.δ
  δ_le : p.δ ≤ 1/4
  σ_pos : 0 < p.σ
  η_pos : 0 < p.η
  η_le : p.η ≤ 1
  ζ_pos : 0 < p.ζ
  ε₁_pos : 0 < p.ε₁
  εcov_pos : 0 < p.εcov
  ε_pos : 0 < p.ε
  ε_le : p.ε ≤ p.w/8
  terminal : K^((D:ℝ)+1-(p.n:ℝ)*rate/2) < 1
  dimension : (2*(p.n:ℝ)+2)^2 * (K^(D+1))^2 ≤ K^p.D₀
  relative : (2+(D:ℝ)+log (2/p.η))^L₀ ≤ log K
  signal : p.δ ≤ residualGain p.n (exp (C₀*((D:ℝ)+1))) / 8
  accuracy : p.H^2 * p.η ≤ residualGain p.n (exp (C₀*((D:ℝ)+1))) * (1/2)^2
  projection : 9*p.ζ + productBound p.n * p.H^2 * K^(-(1/16:ℝ)) ≤
    residualGain p.n (exp (C₀*((D:ℝ)+1))) * (1/2)^2
  growth : p.G₀ = TangentQuantum.growth C (5*p.D₀) rate
  gain : 8*p.w ≤ TangentCoarse.gain K p.D₀ p.δ B
  markov : (10^6*((p.n:ℝ)+1)*(2+p.D₀)^B*p.G₀/p.w)^8 ≤ p.G
  sigma : p.σ ≤ 1/(10^4*((levels p.D₀:ℝ)+1))
  gap : 100*((levels p.D₀:ℝ)+2)*((p.N:ℝ)+1)*p.σ ≤ 1/100
  log_gap : 10^7/p.σ ≤ log K
  regularize : (2 + log (2+1) + log (2*p.D₀) + 1/p.σ)^J ≤ log K
  rescale : ∀ r : ℝ, (8*p.H)^4 * K^(r-p.σ/2) ≤ K^r
  stable : 10^4*(8*p.H)^2*K^(-p.σ/3) ≤ min (p.δ^2) (p.εcov^2)
  degree : TangentCoarse.size K p.D₀ p.δ ^ U ≤ log p.m₀
  search : (TangentCoarse.size K p.D₀ p.δ + log p.m₀ + 1/p.σ)^U ≤ log K
  trial : ∀ m, p.possible B m → TangentCoarse.work K p.D₀ p.δ p.σ m p.ε ^ U ≤ log K
  rank : ∀ m, p.possible B m → ∀ ε' : ℝ,
    exp (-(TangentCoarse.work K p.D₀ p.δ p.σ m p.ε ^ U)) ≤ ε' → ε' ≤ p.ε →
    (p.N:ℝ)*p.T*TangentQuantum.rankCost K (5*p.D₀) rate m ε' L ≤ K^(rate/2)
  precision : ∀ m, p.possible B m → p.ε ≤ (m:ℝ)^(-0.225:ℝ) ∧ (m:ℝ)^(-0.225:ℝ) ≤ 1
  compress : p.G*p.H*p.ε ≤ p.ε₁
  covariance : p.εcov*p.G ≤ p.w/2
  clip : 2/p.R^2+p.εcov^2 ≤ (p.w/(4*p.G₀))^2
  perturb : 16*p.R*((p.n:ℝ)+1)*p.ε₁ ≤ p.w
  double : 8*p.R ≤ p.w*√p.h
  cost : (p.T:ℝ)*(K^(2*rate) + 2*log (10^4*p.G/p.w)) ≤ K^(0.05:ℝ)
  coefficient : ((p.n:ℝ)+1)^2 * p.a (p.N*p.T) p.n ≤ p.H^2
  product : (2*(p.n:ℝ)+1)^2 * p.b (p.N*p.T) (2*p.n) ≤ p.ζ^2
  stop : 2*p.H < (2:ℝ)^p.N * (1/2)

end LogRank.TangentBudget
