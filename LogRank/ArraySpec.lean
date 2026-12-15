module

public import Challenge

/-! The inverse theorem with counting-measure convolution and arbitrary scale. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LogRank

variable {A : Type} [Fintype A] [AddCommGroup A]

/-- Minimum mass discarded to keep at most one point per coset.
For nonnegative weights a minimizer can keep a heaviest point in each
occupied coset. -/
def cosetLoss (S : Finset A) (p : A → ℝ) (H : AddSubgroup A) : ℝ :=
  (S.powerset.filter (fun F => ∀ s ∈ F, ∀ t ∈ F, s - t ∈ H → s = t)).inf'
    (by exact ⟨∅, by simp⟩) (fun F => ∑ x ∈ S \ F, p x)

def ArrayEstimate (d K c : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] [AddCommGroup A] (a : A → ℂ),
    let S := univ.filter fun s => a s ≠ 0
    let L := ∑ s, ‖a s‖
    (S.card : ℝ) ≤ K ^ d →
    (∀ B : Finset A, (∀ b ∈ B, ∃ s ∈ S, ∃ t ∈ S, b = s - t) →
      cosetLoss S (fun s => ‖a s‖ / L) (AddSubgroup.closure (B : Set A)) ≤ B.card / K) →
    c * L ^ 2 ≤ ∑ h, ‖∑ s, a s * a (h - s)‖

def ArrayInverse : Prop :=
  ∀ d : ℝ, 1 ≤ d → ∃ K₀ c : ℝ, 2 ≤ K₀ ∧ 0 < c ∧
    ∀ K : ℝ, K₀ ≤ K → ArrayEstimate d K c

/-- Explicit lower bound, with no restriction on the orders of the elements.
The zero array is included. -/
def QuantitativeArrayInverse : Prop :=
  ∀ d : ℝ, 1 ≤ d →
    let D : ℕ := 10^9 * ⌈d⌉₊
    ∀ K : ℝ, 1 ≤ K → 10^15 * (D:ℝ)^3 ≤ Real.log K →
      ArrayEstimate d K (Real.exp (-30*(D:ℝ)^2))

end LogRank
