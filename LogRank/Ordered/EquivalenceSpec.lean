module
public import LogRank.Switching.Spec

/-!
# A bounded-height formulation of the log-rank conjecture
-/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset Switching
open scoped Classical

variable {X Y : Type}

/-- m increments, cost c per increment, at most k distinct heights on
each input pair. The two parameters charged are log length and bit cost. -/
def Realization (f : X → Y → Bool) (k d : ℕ) : Prop :=
  ∃ (m c : ℕ) (s : ℕ → X → Y → ℝ), Nat.clog 2 (2+m)+c ≤ d ∧
    (∀ x y, s 0 x y = 0) ∧ Steps s m c ∧
    (∀ x y, ((Icc 0 m).image fun i => s i x y).card ≤ k) ∧
    ∀ x y, s m x y = bit (f x y)

def BoundedHeightConjecture : Prop :=
  ∃ k C p : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool),
    Realization f k (C*(Nat.clog 2 (2+Switching.rank f))^p)

/-- In a disjoint cover by 1-rectangles, each true entry is counted
exactly once and false entries are never counted. -/
def DisjointOnes (f : X → Y → Bool) (m : ℕ) : Prop :=
  ∃ (a : ℕ → X → Bool) (b : ℕ → Y → Bool),
    ∀ x y, (∑ i ∈ range m, if a i x && b i y then 1 else 0 : ℕ) = if f x y then 1 else 0

def PartitionConjecture : Prop :=
  ∃ C p : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool),
    ∃ m : ℕ, m ≤ 2^(C*(Nat.clog 2 (2+Switching.rank f))^p) ∧ DisjointOnes f m

end LogRank.Ordered
