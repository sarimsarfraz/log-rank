module
public import LogRank.Certificate

/-! Finite statements for preparing a maximal representation. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace LogRank

def BroadTheorem : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ K₀ : ℝ, ∃ R : ℕ, 1 ≤ R ∧ ∀ K : ℝ, K₀ ≤ K →
    ∀ (A : Type) [Fintype A] [AddCommGroup A] (p : A → ℝ) (S : Finset A),
    IsLaw p → (∀ x, x ∈ S ↔ p x ≠ 0) → (S.card : ℝ) ≤ K ^ d → NoFold p S K →
    BroadLists p n R ε

def CapacityTheorem : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ D : ℕ, ∀ n m : ℕ, 1 ≤ n → ∀ C c : ℝ, 1 ≤ C → 0 < c → c ≤ 1 →
    ∃ K₀ η : ℝ, 0 < η ∧ ∀ K : ℝ, K₀ ≤ K →
    ∀ (A I : Type) [Fintype A] [AddCommGroup A] [Fintype I] [DecidableEq I],
    Fintype.card I = n → ∀ (p : A → ℝ) (S : Finset A),
    IsLaw p → (∀ x, x ∈ S ↔ p x ≠ 0) → (S.card : ℝ) ≤ K ^ d → NoFold p S K →
    ∀ (E : (I → A) → Prop) (g : (I → A) → A) (J : Finset I),
    c ≤ mass p E → Cert p E g m C → D < J.card →
    ∃ j ∈ J, ∃ h, Uses (univ.erase j) h ∧ η ≤ mass p (fun x => E x ∧ g x = h x)

def ReplicationTheorem : Prop :=
  ∀ (A I : Type) [Fintype A] [AddCommGroup A] [Fintype I] [DecidableEq I]
    (p : A → ℝ) (N : ℕ) (E : (I → A) → Prop) (g : (I → A) → A) (m : ℕ) (C : ℝ),
    IsLaw p → 1 ≤ C → Cert p E g m C →
    let F := fun x : Fin N × I → A => ∀ r : Fin N, E (fun i => x (r,i))
    mass p F = (mass p E) ^ N ∧
    ∀ r : Fin N,
    Cert p F (fun x => g (fun i => x (r,i))) m C ∧
    ∀ (j : I) (h : (Fin N × I → A) → A),
    Uses (univ.erase (r,j)) h →
    ∃ h' : (I → A) → A, Uses (univ.erase j) h' ∧
      mass p (fun x => F x ∧ g (fun i => x (r,i)) = h x) ≤
      mass p (fun x => E x ∧ g x = h' x)

end LogRank
