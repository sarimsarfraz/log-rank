module
public import LogRank.Certificate

/-! Finite overlap and uniqueness statements. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace LogRank

def AgreementTheorem : Prop :=
  ∀ (A I : Type) [Fintype A] [AddCommGroup A] [Fintype I] [DecidableEq I]
    (p : A → ℝ) (E : (I → A) → Prop) (g h : (I → A) → A) (J K : Finset I),
    IsLaw p → Uses J g → Uses K h → (∀ x, E x → g x = h x) →
    ∃ r, Uses (J ∩ K) r ∧ (mass p E)^2 ≤ mass p (fun x => E x ∧ g x = r x)

def OffsetTheorem : Prop :=
  ∀ (A I : Type) [Fintype A] [AddCommGroup A] [Fintype I] [DecidableEq I]
    (p : A → ℝ) (S : Finset A) (K : ℝ) (E : (I → A) → Prop) (g h : (I → A) → A)
    (m n : ℕ) (C D : ℝ), IsLaw p → (∀ x, x ∈ S ↔ p x ≠ 0) →
    0 < K → NoFold p S K → 1 ≤ C → 1 ≤ D → Cert p E g m C → Cert p E h n D →
    ∀ t : A, t ≠ 0 → (∀ x, E x → g x - h x = t) → mass p E ≤ (C^2 + D^2)/K

def IdentityTheorem : Prop :=
  ∀ (A : Type) [Fintype A] [AddCommGroup A] (p : A → ℝ), IsLaw p →
    Cert p (fun _ : Unit → A => True) (fun x => x ()) 0 1

end LogRank
