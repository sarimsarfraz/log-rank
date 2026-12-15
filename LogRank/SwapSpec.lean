module
public import LogRank.Probability
public import Mathlib.Analysis.Complex.Basic

/-! The sub-stochastic rearrangement of two samples. -/
@[expose] public section
noncomputable section
namespace LogRank
open Finset
open scoped Classical

variable {A : Type} [Fintype A] [AddCommGroup A]

def convSq (a : A → ℂ) (h : A) : ℂ := ∑ s, a s * a (h - s)

def Swap (p : A → ℝ) (σ : A → ℂ) (W : A → A → A → A → ℝ) (δ : ℝ) : Prop :=
  (∀ a, ‖σ a‖ = 1) ∧
  (∀ a b x y, 0 ≤ W a b x y) ∧
  (∀ a b, ∑ x, ∑ y, W a b x y ≤ 1) ∧
  (∑ a, ∑ b, p a * p b * (1 - ∑ x, ∑ y, W a b x y)) ≤ 4 * δ ∧
  (∀ x y, ∑ a, ∑ b, p a * p b * W a b x y ≤ 6 * p x * p y) ∧
  (∀ a b x y, W a b x y ≠ 0 → a + b = x + y ∧ 1 ≤ ‖σ a * σ b - σ x * σ y‖)

def SwapTheorem : Prop :=
  ∀ (A : Type) [Fintype A] [AddCommGroup A] (a : A → ℂ) (δ : ℝ),
    (∑ s, ‖a s‖) = 1 → (∑ h, ‖convSq a h‖) ≤ δ →
    (∀ s, ‖a s‖ ^ 2 ≤ δ) ∧ ∃ σ W, Swap (fun s => ‖a s‖) σ W δ

/-- Normalized form of the advertised inverse theorem. -/
def InverseTheorem : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ K₀ δ : ℝ, 2 ≤ K₀ ∧ 0 < δ ∧
    ∀ (K : ℝ), K₀ ≤ K →
    ∀ (A : Type) [Fintype A] [AddCommGroup A] (a : A → ℂ) (S : Finset A),
      (∑ s, ‖a s‖) = 1 → (∀ s, s ∈ S ↔ a s ≠ 0) → (S.card : ℝ) ≤ K ^ d →
      NoFold (fun s => ‖a s‖) S K → δ ≤ ∑ h, ‖convSq a h‖

end LogRank
