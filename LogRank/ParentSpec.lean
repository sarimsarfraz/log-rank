module

public import LogRank.Probability

/-! The finite statement used when maximizing the number of essential inputs. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank

/-- A normalized coupling of two tuples with equal sums and bounded product densities
cannot have an output requiring more essential coordinates than the list exponent.
The padding length and prediction threshold depend only on the displayed constants.
It is enough that the output be a function of the entire input tuple. -/
def ParentTheorem : Prop :=
  ∀ (D n : ℕ) (C : ℝ), 1 ≤ n → 1 ≤ C →
    ∃ N : ℕ, 1 ≤ N ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ (A I : Type) [Fintype A] [AddCommGroup A] [Fintype I] [DecidableEq I],
    Fintype.card I = n → ∀ p : A → ℝ, IsLaw p →
    (∀ ν : A → ℝ, IsLaw ν → (∀ a, ν a ≤ C * p a) → ListsAt ν N D) →
    ∀ μ : (I → A) → (I → A) → ℝ,
    (∀ x y, 0 ≤ μ x y) → (∑ x, ∑ y, μ x y) = 1 →
    (∀ x, ∑ y, μ x y ≤ C * iid p x) → (∀ y, ∑ x, μ x y ≤ C * iid p y) →
    (∀ x y, μ x y ≠ 0 → ∑ i, x i = ∑ i, y i) →
    ∀ (i₀ : I) (g : (I → A) → A) (J : Finset I),
    (∀ x y, μ x y ≠ 0 → g x = y i₀) →
    (∀ j ∈ J, ∀ h : (I → A) → A,
      (∀ x x', (∀ i, i ≠ j → x i = x' i) → h x = h x') →
      (∑ x, ∑ y, if h x = y i₀ then μ x y else 0) ≤ δ) →
    J.card ≤ D

end LogRank
