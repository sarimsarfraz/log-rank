module
public import LogRank.SongZhang.MixedSpec

/-! Quantitative goal in weighted singular coordinates. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

/-- Existence of a large monochromatic rectangle under a product law
in the prepared coordinates. No norm cap on evaluations is required. -/
def Rectangles : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
  ∀ {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]
    (μ : Law X) (ν : Law Y) (u : X → ι → ℝ) (v : Y → ι → ℝ) (σ : ι → ℝ),
    let k := 1000*(n:ℝ)^(1/3:ℝ)
    0 < Fintype.card ι → Fintype.card ι ≤ n →
    (∀ i, 0 < σ i) → (∑ i, (σ i)^2) = 1 →
    White μ u → White ν v → Quadratic μ u (4*((n:ℝ)/k)) →
    Quadratic ν v (4*((n:ℝ)/k)) →
    (∀ x y, (point σ u x ⬝ᵥ v y)^2 = 1) →
    ∃ (A : X → Prop) (B : Y → Prop) (s : ℝ),
      (∀ x y, A x → B y → point σ u x ⬝ᵥ v y = s) ∧
      exp (-(C * (n:ℝ)^(1/3:ℝ) * log (2*(n:ℝ))^7)) ≤ μ.prob A * ν.prob B

end LogRank.SongZhang.Gram
