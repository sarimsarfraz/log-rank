module

public import LogRank.Inventory.Balance.Mass
public import Mathlib.Algebra.BigOperators.Field

/-! The auxiliary law is proportional to the squared coefficient
magnitude divided by the maximal partition product. Zeros are allowed
on the ambient index set. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Balance.System

variable {V I : Type} [DecidableEq V] {d : ℕ}
  (X : System I V d) (t : Weights V)

def q (i : I) : ℝ := X.p i ^ 2 / t.M (X.e i)

def Z : ℝ := ∑ i ∈ X.S, X.q t i

def aux (i : I) : ℝ := X.q t i / X.Z t

/-- The initial block weights are inclusion probabilities. -/
def start : Weights V := ⟨X.marginal X.p, X.marginal_nn X.nn⟩

def Covers : Prop := ∀ i ∈ X.S, X.p i ≤ t.M (X.e i)

def Supported : Prop := ∀ x ∉ X.support, t x = 0

omit [DecidableEq V] in
lemma p_le_one {i : I} (hi : i ∈ X.S) : X.p i ≤ 1 :=
  (single_le_sum X.nn hi).trans_eq X.total

lemma start_covers : X.Covers X.start := by
  intro i hi
  by_cases h : X.e i = 0
  · rw [h, Weights.M_zero]
    exact X.p_le_one hi
  exact (X.marginal_self X.nn hi).trans (X.start.self_le h)

lemma start_supported : X.Supported X.start := fun _ h => X.marginal_zero h

lemma start_bound : ∑ x ∈ X.support, X.start x ≤ 2 ^ d :=
  X.marginal_sum X.nn X.total

lemma q_nn (i : I) : 0 ≤ X.q t i := div_nonneg (sq_nonneg _) (t.M_nn _)

lemma Z_nn : 0 ≤ X.Z t := sum_nonneg fun _ _ => X.q_nn _ _

lemma aux_nn (i : I) : 0 ≤ X.aux t i := div_nonneg (X.q_nn _ _) (X.Z_nn _)

variable {X t} {u : Weights V} {i : I}

lemma Covers.M_pos (h : X.Covers t) (hi : i ∈ X.S) (hp : X.p i ≠ 0) :
    0 < t.M (X.e i) := (lt_of_le_of_ne' (X.nn _ hi) hp).trans_le (h _ hi)

lemma Covers.q_mul (h : X.Covers t) (hi : i ∈ X.S) :
    X.q t i * t.M (X.e i) = X.p i ^ 2 := by
  by_cases hp : X.p i = 0
  · simp [q, hp]
  exact div_mul_cancel₀ _ (h.M_pos hi hp).ne'

lemma Covers.q_le (h : X.Covers t) (hi : i ∈ X.S) : X.q t i ≤ X.p i := by
  by_cases hp : X.p i = 0
  · simp [q, hp]
  rw [q, div_le_iff₀ (h.M_pos hi hp), sq]
  exact mul_le_mul_of_nonneg_left (h _ hi) (X.nn _ hi)

lemma Covers.Z_le (h : X.Covers t) : X.Z t ≤ 1 :=
  (sum_le_sum fun _ hi => h.q_le hi).trans_eq X.total

lemma Covers.q_mono (h : X.Covers t) (hu : ∀ x, t x ≤ u x) (hi : i ∈ X.S) :
    X.q u i ≤ X.q t i := by
  by_cases hp : X.p i = 0
  · simp [q, hp]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (h.M_pos hi hp) (Weights.M_mono hu _)

lemma Covers.mono (h : X.Covers t) (hu : ∀ x, t x ≤ u x) : X.Covers u :=
  fun i hi => (h i hi).trans (Weights.M_mono hu _)

lemma Covers.lower (h : X.Covers t) : 1 ≤ X.Z t * (1 + ∑ a ∈ X.support, t a) ^ d := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (X.mass_bound t) (X.Z_nn t))
  have hh := sum_mul_sq_le_sq_mul_sq X.S (fun i => Real.sqrt (X.q t i))
    (fun i => Real.sqrt (t.M (X.e i)))
  have hs (i : I) (hi : i ∈ X.S) :
      Real.sqrt (X.q t i) * Real.sqrt (t.M (X.e i)) = X.p i := by
    rw [← Real.sqrt_mul (X.q_nn _ _), h.q_mul hi, Real.sqrt_sq (X.nn _ hi)]
  rw [sum_congr rfl hs, X.total, one_pow] at hh
  simpa only [Real.sq_sqrt (X.q_nn t _), Real.sq_sqrt (t.M_nn _), Z] using hh

lemma Covers.Z_pos (h : X.Covers t) : 0 < X.Z t := by
  refine lt_of_le_of_ne (X.Z_nn _) ?_
  intro hz
  have h₁ := h.lower
  rw [← hz, zero_mul] at h₁
  exact one_ne_zero (le_antisymm h₁ zero_le_one)

lemma Covers.aux_total (h : X.Covers t) : ∑ i ∈ X.S, X.aux t i = 1 := by
  unfold aux
  rw [← sum_div]
  exact div_self h.Z_pos.ne'

lemma Covers.aux_le (h : X.Covers t) (hi : i ∈ X.S) : X.aux t i ≤ 1 :=
  (single_le_sum (fun j _ => X.aux_nn t j) hi).trans_eq h.aux_total

end LogRank.Balance.System
