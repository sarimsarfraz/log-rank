module

public import LogRank.OrderedSpec

/-!
# Elimination by a public dictionary of certifying row traces
-/

@[expose] public section
noncomputable section
namespace LogRank.Trace
open Finset Ordered
open scoped Classical

variable {X Y : Type}

/-- The row set A has a public dictionary. Different columns may
use different functions and different subfamilies of the dictionary. -/
def Dictionary (f : X → Y → ℝ) (A : Finset X) (T : Finset Y)
    (V : Submodule ℝ (X → ℝ)) (n : ℕ) : Prop :=
  ∃ D : Finset (Finset X), D.card ≤ 2^n ∧ (∀ R ∈ D, R ⊆ A) ∧
    ∀ y ∈ T, ∃ v ∈ V, (∃ x ∈ A, v x ≠ 0) ∧
      ∀ x ∈ A, v x ≠ 0 → ∃ R ∈ D, x ∈ R ∧ ∃ c : ℝ, ∀ z ∈ R, f z y = c

def Elimination : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ)
    (S : Finset X) (T : Finset Y) (d l n : ℕ) (V : Submodule ℝ (X → ℝ)),
    1 ≤ d → (Matrix.of f).rank ≤ 2^d → Module.finrank ℝ V ≤ 2^l →
    (∀ A ⊆ S, A.Nonempty → Dictionary f A T V n) →
    BobOn f S T (4*d*(n+l+1))

/-- A private list has an arbitrary private default value and returns the
value attached to the first public predicate satisfied by the row. -/
def run (b : ℝ) (x : X) : List (Finset X × ℝ) → ℝ
  | [] => b
  | (R,c) :: L => if x ∈ R then c else run b x L

def DecisionLists : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ)
    (S : Finset X) (T : Finset Y) (d n : ℕ) (D : Finset (Finset X)),
    1 ≤ d → (Matrix.of f).rank ≤ 2^d → D.card ≤ 2^n →
    (∀ y ∈ T, ∃ (b : ℝ) (L : List (Finset X × ℝ)),
      (∀ p ∈ L, p.1 ∈ D) ∧ ∀ x ∈ S, f x y = run b x L) →
    BobOn f S T (4*d*(2*n+3))

end LogRank.Trace
