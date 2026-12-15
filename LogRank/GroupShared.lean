module

public import LogRank.Certificate

/-!
# Labels in a commutative monoid

Tensor products of representations give a commutative monoid of keys.
Its operation is written additively. The monoid need not be finite or
cancellative, and a sum of keys need not itself be the key of a label.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank

variable {A M : Type} [Fintype A] [AddCommMonoid M]

/-- Lists recover a designated summand label given only the total key. -/
def KeyLists (key : A → M) (p : A → ℝ) (N R : ℕ) (ε : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = N → ∀ i : I,
    ∃ L : M → Finset A, (∀ a, (L a).card ≤ R) ∧
      (∑ x : I → A, if x i ∈ L (∑ j, key (x j)) then (0 : ℝ) else iid p x) ≤ ε

/-- A substochastic kernel on pairs. It preserves the total key and the
product measure dominates the image of the product measure. -/
structure KeySwap (key : A → M) (p : A → ℝ) (Q : A → A → A → A → ℝ) : Prop where
  nonneg : ∀ a b u v, 0 ≤ Q a b u v
  row : ∀ a b, (∑ u, ∑ v, Q a b u v) ≤ 1
  output : ∀ u v, (∑ a, ∑ b, p a * p b * Q a b u v) ≤ p u * p v
  preserves : ∀ a b u v, Q a b u v ≠ 0 → key a + key b = key u + key v

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A bounded-density completion witnessing a label on a visible event.
The key of the complete tuple is preserved on every successful input. -/
def KeyCert (key : A → M) (p : A → ℝ) (E : (I → A) → Prop) (g : (I → A) → A)
    (m : ℕ) (C : ℝ) : Prop :=
  ∃ (i₀ : I ⊕ Fin m) (ok : (I → A) → (Fin m → A) → Prop)
    (Y : (I → A) → (Fin m → A) → (I ⊕ Fin m → A)),
    (∀ x u, ok x u → E x ∧ Y x u i₀ = g x ∧
        ∑ j, key (Y x u j) = (∑ j, key (x j)) + ∑ j, key (u j)) ∧
    (∀ x, E x → 1 ≤ C * ∑ u, if ok x u then iid p u else 0) ∧
    (∀ y, (∑ x, ∑ u, if ok x u ∧ Y x u = y then iid p x * iid p u else 0) ≤ C * iid p y)

end LogRank
