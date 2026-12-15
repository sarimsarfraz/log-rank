module

public import LogRank.ScaleAlgebra.Graded
public import LogRank.ScaleBalance.Sample

/-!
# A relative second tensor estimate and the one-sided square inequality
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {X Y U V W : Type} [Fintype X] [Fintype Y]

/-- Stack a matrix-valued field using the square roots of its probabilities. -/
def weightedStack (ν : Law X) (f : X → Matrix U V ℝ) : Matrix (X × U) V ℝ :=
  Matrix.of fun i j => √(ν i.1) * f i.1 i.2 j

def matMean (ν : Law X) (f : X → Matrix U V ℝ) : Matrix U V ℝ := ∑ x, ν x • f x

def center (ν : Law X) (f : X → Matrix U V ℝ) (x : X) := f x - matMean ν f

def doubleSample (μ : Law Y) (s : Y → V → ℝ) :=
  sample μ fun y => prodVec (s y) (s y)

variable [Fintype V] [Fintype W]

def thetaRoot [DecidableEq V] (μ : Law Y) (s : Y → V → ℝ) :=
  root (second_psd μ s)

/-- A comparison in positive order, allowing an additional small trace error. -/
structure Relative (μ : Law Y) (s : Y → V → ℝ) (M η : ℝ) : Prop where
  hM : 1 ≤ M
  hη : 0 ≤ η
  comparison : ∃ Δ : Mat (V × V), Δ.PosSemidef ∧ Δ.trace ≤ η^2 ∧
    Dom ((doubleSample μ s)ᵀ * doubleSample μ s) (M • (second μ s ⊗ₖ second μ s) + Δ)

/-- The penalty scale counts binary digits of the relative comparison factor. -/
def scale (n : ℕ) (M : ℝ) : ℕ := (n+1)^2 + ⌈log M / log 2⌉₊

def polynomialGain (n : ℕ) (M : ℝ) : ℝ := ((2:ℝ)^(1000*(n+1)*scale n M))⁻¹

def residualGain (n : ℕ) (M : ℝ) : ℝ := polynomialGain n M ^ 10

def productBound (n : ℕ) : ℝ := ((n:ℝ)+1)*2^n

/-- The one-sided estimate is homogeneous in the coefficient matrix. -/
def OneSided : Prop :=
  ∀ {Y V W : Type} [Fintype Y] [Fintype V] [DecidableEq V] [Fintype W]
    {n : ℕ} {M η : ℝ} {μ : Law Y} {s : Y → V → ℝ} {A : Matrix (Graded W n) V ℝ},
    1 ≤ n → Relative μ s M η → Symmetric A →
    fnorm A ^ 2 * η ≤ polynomialGain n M * nuclear (A * thetaRoot μ s)^2 →
    polynomialGain n M * nuclear (A * thetaRoot μ s)^2 ≤
      nuclear (square A * (doubleSample μ s)ᵀ)

end LogRank.TangentAlgebra

