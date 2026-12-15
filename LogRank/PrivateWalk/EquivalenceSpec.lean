module
public import LogRank.PrivateWalkSpec
public import LogRank.Ordered.EquivalenceSpec

/-! Private lists of signed predicate moves and arbitrary weighted lists. -/
@[expose] public section
noncomputable section
namespace LogRank.PrivateWalk
open Finset Ordered
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D K : ℕ}


/-- Each column has a private word over the same R signed Boolean moves.
The intermediate integer values must stay between -B and B on every row. -/
def SignedWalk (f : X → Y → Bool) (B d : ℕ) : Prop :=
  ∃ (R : ℕ) (D : Fin R → X → Bool) (L : Y → List (Fin R × ℤ)),
    Nat.clog 2 (2+R) ≤ d ∧
    (∀ y, ∀ z ∈ L y, z.2 = 1 ∨ z.2 = -1) ∧
    (∀ x y j, -(B:ℤ) ≤ value D x ((L y).take j) ∧ value D x ((L y).take j) ≤ B) ∧
    ∀ x y, value D x (L y) = if f x y then 1 else 0

def WeightedWalk (f : X → Y → Bool) (k d : ℕ) : Prop :=
  ∃ (R : ℕ) (D : Fin R → X → Bool) (L : Y → List (Fin R × ℝ)),
    Nat.clog 2 (2+R) ≤ d ∧ bounded D L k ∧ ∀ x y, value D x (L y) = Switching.bit (f x y)

def SignedConjecture : Prop :=
  ∃ B C p : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool),
    SignedWalk f B (C * Nat.clog 2 (2+Switching.rank f)^p)

def WeightedConjecture : Prop :=
  ∃ k C p : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool),
    WeightedWalk f k (C * Nat.clog 2 (2+Switching.rank f)^p)

end LogRank.PrivateWalk
