module
public import LogRank.SpanWalkSpec
public import LogRank.Ordered.EquivalenceSpec

/-! Dimension-based formulations of the unrestricted log-rank conjecture. -/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Finset Ordered Switching
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}


def SpanRealization (f : X → Y → Bool) (k d : ℕ) : Prop :=
  ∃ (m c : ℕ) (s : ℕ → X → Y → ℝ), Nat.clog 2 (2+width s m)+c ≤ d ∧
    (∀ x y, s 0 x y = 0) ∧ VectorSteps s m c ∧ VectorHeights s m k ∧
    ∀ x y, s m x y = bit (f x y)

/-- The walk may have any length. All entries have to be Boolean at
every time. One signed rectangle is added at each step. -/
def BooleanWalk (f : X → Y → Bool) (d : ℕ) : Prop :=
  ∃ (m : ℕ) (s : ℕ → X → Y → ℝ), Nat.clog 2 (2+width s m)+1 ≤ d ∧
    (∀ x y, s 0 x y = 0) ∧
    (∀ i < m, ∃ (a : X → Bool) (b : Y → Bool) (σ : Bool),
      ∀ x y, s (i+1) x y - s i x y = if a x && b y then sign σ else 0) ∧
    (∀ i ≤ m, ∀ x y, s i x y = 0 ∨ s i x y = 1) ∧
    ∀ x y, s m x y = bit (f x y)

def DimensionConjecture : Prop :=
  ∃ k C p : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool),
    SpanRealization f k (C*(Nat.clog 2 (2+Switching.rank f))^p)

def WalkConjecture : Prop :=
  ∃ C p : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool),
    BooleanWalk f (C*(Nat.clog 2 (2+Switching.rank f))^p)

end LogRank.SpanWalk
