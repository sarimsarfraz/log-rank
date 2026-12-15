module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Subgroup.Basic

/-! Interfaces between the entropy, padding and rearrangement arguments.
All laws here are ordinary finite sums of real weights. -/
@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank

def IsLaw {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def iid {I A : Type} [Fintype I] (p : A → ℝ) (x : I → A) : ℝ := ∏ i, p (x i)

def NoFold {A : Type} [Fintype A] [AddCommGroup A]
    (p : A → ℝ) (S : Finset A) (K : ℝ) : Prop :=
  ∀ B : Finset A, (∀ b ∈ B, ∃ s ∈ S, ∃ t ∈ S, b = s - t) →
    ∃ F : Finset A, F ⊆ S ∧
      (∀ s ∈ F, ∀ t ∈ F, s - t ∈ AddSubgroup.closure (B : Set A) → s = t) ∧
      (∑ x ∈ S \ F, p x) ≤ (B.card : ℝ) / K

def ListsAt {A : Type} [Fintype A] [AddCommGroup A]
    (ν : A → ℝ) (n D : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = n → ∀ i : I,
    ∃ L : A → Finset A, (∀ a, (L a).card ≤ (2 * n) ^ D) ∧
      (∑ x : I → A, if x i ∈ L (∑ j, x j) then (0 : ℝ) else iid ν x) ≤ 1 / 16

def ListTheorem : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ D : ℕ, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, 1 ≤ n →
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
    ∀ (A : Type) [Fintype A] [AddCommGroup A] (p : A → ℝ) (S : Finset A),
    IsLaw p → (∀ x, x ∈ S ↔ p x ≠ 0) → (S.card : ℝ) ≤ K ^ d → NoFold p S K →
    ∀ ν : A → ℝ, IsLaw ν → (∀ x, ν x ≤ C * p x) → ListsAt ν n D

end LogRank
