module
public import LogRank.SwapSpec

/-!
# Sum-preserving certificates

All inputs in a finite family use the same coordinate set I. An edge may
supply extra independent inputs. The successful completions of every x in
the current event have mass at least 1/C. Their deterministic outputs have
density at most C against the independent product on the enlarged space.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace LogRank
variable {A I : Type}

def Uses (J : Finset I) (g : (I → A) → A) : Prop :=
  ∀ x y, (∀ i ∈ J, x i = y i) → g x = g y

def mass [Fintype I] [DecidableEq I] [Fintype A] (p : A → ℝ)
    (E : (I → A) → Prop) : ℝ :=
  ∑ x : I → A, if E x then iid p x else 0

def BroadLists [Fintype A] [AddCommGroup A] (p : A → ℝ) (N R : ℕ) (ε : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J], Fintype.card J = N → ∀ i : J,
    ∃ L : A → Finset A, (∀ a, (L a).card ≤ R) ∧
      (∑ x : J → A, if x i ∈ L (∑ j, x j) then (0 : ℝ) else iid p x) ≤ ε

variable [Fintype A] [AddCommGroup A] [Fintype I] [DecidableEq I]

def Cert (p : A → ℝ) (E : (I → A) → Prop) (g : (I → A) → A) (m : ℕ) (C : ℝ) : Prop :=
  ∃ (i₀ : I ⊕ Fin m) (ok : (I → A) → (Fin m → A) → Prop)
    (Y : (I → A) → (Fin m → A) → (I ⊕ Fin m → A)),
    (∀ x u, ok x u → E x ∧ Y x u i₀ = g x ∧
        ∑ j, Y x u j = (∑ j, x j) + ∑ j, u j) ∧
    (∀ x, E x → 1 ≤ C * ∑ u, if ok x u then iid p u else 0) ∧
    (∀ y, (∑ x, ∑ u, if ok x u ∧ Y x u = y then iid p x * iid p u else 0) ≤ C * iid p y)

def FusionTheorem : Prop :=
  ∀ (C c : ℝ), 1 ≤ C → 0 < c → c ≤ 1 → ∃ ε : ℝ, 0 < ε ∧
    ∀ R : ℕ, 1 ≤ R → ∃ c' D : ℝ, 0 < c' ∧ 1 ≤ D ∧
    ∀ (A I : Type) [Fintype A] [AddCommGroup A] [Fintype I] [DecidableEq I]
      (p : A → ℝ) (σ : A → ℂ) (W : A → A → A → A → ℝ)
      (m n : ℕ) (E : (I → A) → Prop) (g h : (I → A) → A) (J K : Finset I),
    IsLaw p → Swap p σ W ε → BroadLists p (2 * Fintype.card I + m + n) R ε →
    c ≤ mass p E → Cert p E g m C → Cert p E h n C → Uses J g → Uses K h → Disjoint J K →
    ∃ (F : (I → A) → Prop) (a b : (I → A) → A),
      c' ≤ mass p F ∧ (∀ x, F x → E x ∧ g x + h x = a x + b x ∧
        1 ≤ ‖σ (g x) * σ (h x) - σ (a x) * σ (b x)‖) ∧
      Cert p F a (Fintype.card I + m + n) D ∧ Cert p F b (Fintype.card I + m + n) D

end LogRank
