module
public import LogRank.SongZhang.Basic

/-! Input from regularization of a marginal of a sign matrix. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

/-- The coordinates in α are any spanning selection of columns. Only
the likelihood and variance conclusions of Lemma 3.2 are needed here. -/
def Regularization : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ n₀ : ℕ,
  ∀ {X α : Type} [Fintype X] [Fintype α] [DecidableEq α]
    (p : Law X) (a : X → α → ℝ) {n : ℕ} {V : ℝ},
    n₀ ≤ n → Fintype.card α ≤ n + 1 → 0 < Fintype.card α →
    (∀ x i, a x i = -1 ∨ a x i = 1) → 1 ≤ V → V ≤ n →
    ∃ μ : Law X, (∀ x, μ x ≤ exp (C * (n:ℝ) / V * log (2*(n:ℝ))) * p x) ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (u : X → ι → ℝ),
      (∀ i, ∃ w : α → ℝ, ∀ x, 0 < μ x → u x i = a x ⬝ᵥ w) →
      White μ u → Quadratic μ u (4*V)

end LogRank.SongZhang
