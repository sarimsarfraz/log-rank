module

public import LogRank.TangentAlgebra.Spec

/-!
# The relative size of a centered field of Gaussian coefficients
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentResidual
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function TangentAlgebra

variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  [DecidableEq V]

/-- The first pairing of a coefficient field against the fixed law. -/
def pairing {U : Type} [Fintype U] (μ : Law Y) (s : Y → V → ℝ) (ν : Law X)
    (f : X → Matrix U V ℝ) : ℝ :=
  nuclear (weightedStack ν f * thetaRoot μ s)

/-- A small averaged square forces a substantial centered part. -/
def Criterion : Prop :=
  ∀ {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W] [DecidableEq V]
    {n : ℕ} {M η H l : ℝ} {μ : Law Y} {s : Y → V → ℝ} {ν : Law X}
    {f : X → Matrix (Graded W n) V ℝ},
    1 ≤ n → Relative μ s M η → (∀ x, 0 < ν x → Symmetric (f x)) →
    1 ≤ H → fnorm (weightedStack ν f) ≤ H → 0 < l → l ≤ pairing μ s ν f →
    H^2 * η ≤ residualGain n M * l^2 →
    nuclear (matMean ν (fun x => square (f x)) * (doubleSample μ s)ᵀ) ≤
      residualGain n M * l^2 →
    residualGain n M * pairing μ s ν f < pairing μ s ν (center ν f)

/-- It suffices to bound a single projected square on every supported label. -/
def Projected : Prop :=
  ∀ {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W] [DecidableEq V]
    {n : ℕ} {M η H l κ ζ : ℝ} {μ : Law Y} {s : Y → V → ℝ} {ν : Law X}
    {f : X → Matrix (Graded W n) V ℝ} {P : Mat (V × V)},
    1 ≤ n → Relative μ s M η → (∀ x, 0 < ν x → Symmetric (f x)) →
    1 ≤ H → fnorm (weightedStack ν f) ≤ H → 0 < l → l ≤ pairing μ s ν f →
    H^2 * η ≤ residualGain n M * l^2 →
    Pᵀ = P → fnorm (doubleSample μ s) ≤ 9 →
    fnorm (doubleSample μ s - doubleSample μ s * P) ≤ κ →
    (∀ x, 0 < ν x → fnorm (square (f x) * P) ≤ ζ) →
    9*ζ + productBound n * H^2 * κ ≤ residualGain n M * l^2 →
    residualGain n M * pairing μ s ν f < pairing μ s ν (center ν f)

end LogRank.TangentResidual

