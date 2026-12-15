module

public import LogRank.GroupShared

/-! Finite fusion with visible-input-dependent retention. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank

/-- `W z u v` is the reference kernel weight times the probability that
the test at `z` accepts `(u,v)`. Each row retains mass at least `τ`,
up to a charge depending on the incoming labels. The expected charge
under the reference product law is at most `ε`. -/
structure KeyRetention {A I : Type} [Fintype A] (p : A → ℝ) (E : (I → A) → Prop)
    (g h : (I → A) → A) (Q : A → A → A → A → ℝ)
    (W : (I → A) → A → A → ℝ) (cost : A → A → ℝ) (τ ε : ℝ) : Prop where
  nonneg : ∀ z, E z → ∀ a b, 0 ≤ W z a b
  dominated : ∀ z, E z → ∀ a b, W z a b ≤ Q (g z) (h z) a b
  ample : ∀ z, E z → τ ≤ cost (g z) (h z) + ∑ a, ∑ b, W z a b
  cost_nonneg : ∀ a b, 0 ≤ cost a b
  cost_bound : (∑ a, ∑ b, p a * p b * cost a b) ≤ ε

/-- The new labels depend only on the visible input. Their joint atom
retains a fixed positive mass of successful tests at each retained input.
The required precision `ε` is independent of the list size and all dimensions. -/
def GroupFusionTheorem : Prop :=
  ∀ (C c τ : ℝ), 1 ≤ C → 0 < c → 0 < τ → ∃ ε : ℝ, 0 < ε ∧
    ∀ R : ℕ, 1 ≤ R → ∃ β D t : ℝ, 0 < β ∧ 1 ≤ D ∧ 0 < t ∧
    ∀ (A I M : Type) [Fintype A] [Fintype I] [DecidableEq I] [AddCommMonoid M]
      (key : A → M) (p : A → ℝ) (Q : A → A → A → A → ℝ)
      (W : (I → A) → A → A → ℝ) (cost : A → A → ℝ)
      (m n : ℕ) (E : (I → A) → Prop) (g h : (I → A) → A) (J K : Finset I),
    IsLaw p → KeySwap key p Q → KeyRetention p E g h Q W cost τ ε →
    KeyLists key p (2 * Fintype.card I + m + n) R ε →
    c ≤ mass p E → KeyCert key p E g m C → KeyCert key p E h n C →
    Uses J g → Uses K h → Disjoint J K →
    ∃ (F : (I → A) → Prop) (a b : (I → A) → A),
      β ≤ mass p F ∧ (∀ z, F z → E z ∧
        key (g z) + key (h z) = key (a z) + key (b z) ∧ t ≤ W z (a z) (b z)) ∧
      KeyCert key p F a (Fintype.card I + m + n) D ∧ KeyCert key p F b (Fintype.card I + m + n) D

end LogRank
