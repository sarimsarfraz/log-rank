module

public import LogRank.ScaleTransfer.Escape

/-!
# Transfer parameter interface

A single integer majorant S bounds the inputs to all polynomial
estimates. The exponent n can be chosen after those estimates.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


/-- The sequence of scores used for the pointwise choice of level. -/
def levelScore (τ F : ℝ) (j : ℕ) := τ*(F/gap)^j

structure Regime (K D R e τ F d : ℝ) (S J u q n : ℕ) : Prop where
  big : (10:ℝ)^100 ≤ S
  size : 2 ≤ K
  dim : 1 ≤ D
  op : 4 ≤ R
  prob : 0 < e
  prob_le : e ≤ 1
  signal : 0 < τ
  signal_le : τ ≤ 1
  slack : gap ≤ F
  power : F^2 ≤ (2:ℝ)^u
  tol : 0 < d
  tol_le : d ≤ τ/100
  factor : (q:ℝ) ≤ S
  dim_le : D ≤ S
  op_le : R ≤ S
  log_le : log K ≤ S
  slack_le : F ≤ S
  layers : (J:ℝ) ≤ S
  last : F^J ≤ S
  signal_inv : 1/τ ≤ S
  tol_inv : 1/d ≤ S
  rate_le : rate u D (e/8) ≤ S
  precision_inv : 1/precision (rate u D (e/8)) ≤ S
  margin : ∀ j : ℕ, j ≤ J →
    100*d*F^j ≤ levelScore τ F j * precision (rate u D (e/8))
  growth : (S:ℝ)^n ≤ K^((e/8)/32)

/-- Uniform parameter choices for both transfer conclusions. -/
def ParameterChoice (n : ℕ) (c C : ℝ) (L : ℕ) : Prop :=
  (∀ {K D R e ξ τ : ℝ} {q : ℕ}, 2 ≤ K → 1 ≤ D → 4 ≤ R →
    0 < e → e ≤ 1 → 0 < ξ → ξ ≤ 1 → 0 < τ → τ ≤ 1 →
    (2+D+q+1/e+1/ξ+log (2*R/τ))^L ≤ log K →
    ∃ (F d : ℝ) (S J u : ℕ), Regime K D R e τ F d S J u q n ∧
      K^(c*e) ≤ S ∧ R < levelScore τ F (J+1) ∧
      τ * (τ/R)^ξ * exp (-C*(D+1)*(1+1/ξ)/e) ≤ d) ∧
  (∀ {K D R e τ : ℝ}, 2 ≤ K → 1 ≤ D → 4 ≤ R →
    0 < e → e ≤ 1 → 0 < τ → τ ≤ 1 →
    (2+D+1/e+log (2*R/τ))^L ≤ log K →
    ∃ (d : ℝ) (S u : ℕ), Regime K D R e τ gap d S 0 u 1 n ∧
      τ * exp (-C*(D+1)/e) ≤ d)

end LogRank.ScaleTransfer.Coord
