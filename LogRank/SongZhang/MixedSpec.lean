module
public import LogRank.SongZhang.Basic

/-! Simultaneous estimates for coefficient lists. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]

def diagInv (σ : ι → ℝ) : Mat ι := diagonal fun i => (σ i)⁻¹

def point (σ : ι → ℝ) (u : X → ι → ℝ) (x : X) (i : ι) : ℝ := σ i * u x i

def difference (σ : ι → ℝ) (u : X → ι → ℝ) (x t : X) (i : ι) : ℝ :=
  (point σ u x i - point σ u t i)/2

def linearList (a : X → ι → ℝ) (c : Matrix ι X ℝ) : Mat ι :=
  Matrix.of fun i j => ∑ t, c i t * a t j

def squareList (a : X → ι → ℝ) (c : Matrix ι X ℝ) (i : ι) : Mat ι :=
  ∑ t, c i t • projector (a t)

/-- Only lists nearly realizing a positive trace-one matrix are used.
A dual trace test replaces the general polar decomposition. -/
def Bad (u : X → ι → ℝ) (σ : ι → ℝ) (V : ℝ) (Q : State ι) (x : X) : Prop :=
  ∃ c : Matrix ι X ℝ,
    let B := linearList (difference σ u x) c
    let A := squareList (difference σ u x) c
    9/10 ≤ B.trace ∧
    (∀ H : Mat ι, (∀ v, (H *ᵥ v) ⬝ᵥ (H *ᵥ v) ≤ v ⬝ᵥ v) → |(H * B).trace| ≤ 2) ∧
    V * hs2 B ≤ 1/10^5 ∧
    (∑ i, ∑ j, (B i j)^2 / σ j) ≤ 1/10^5 ∧
    (Fintype.card ι:ℝ) * (∑ i, (A i * diagInv σ * Q.A * diagInv σ * A i).trace) ≤ 1/10^5

def Side (μ : Law X) (u : X → ι → ℝ) (σ : ι → ℝ) (V : ℝ) : Prop :=
  ∃ Q : State ι, μ.prob (Bad u σ V Q) ≤ 1/4

def Mixed : Prop :=
  ∀ {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]
    (μ : Law X) (ν : Law Y) (u : X → ι → ℝ) (v : Y → ι → ℝ) (σ : ι → ℝ) {V : ℝ},
    0 < Fintype.card ι → 1 ≤ V → (∀ i, 0 < σ i) → (∑ i, (σ i)^2) = 1 →
    White μ u → White ν v → Quadratic μ u V → Quadratic ν v V →
    (∀ x y, (point σ u x ⬝ᵥ v y)^2 = 1) →
    Side μ u σ V ∨ Side ν v σ V

end LogRank.SongZhang
