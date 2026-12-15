module
public import LogRank.OrderedSpec

/-!
# Ordered sums in an arbitrary real vector space
-/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y V : Type} [AddCommGroup V]

def VectorSteps (s : ℕ → X → Y → V) (m c : ℕ) : Prop :=
  ∀ i < m, BobProtocol (fun x y => s (i+1) x y - s i x y) c

def VectorHeights (s : ℕ → X → Y → V) (m k : ℕ) : Prop :=
  ∀ x y, ((Icc 0 m).image (fun i => s i x y)).card ≤ k

def VectorSums : Prop :=
  ∃ C : ℕ, ∀ {X Y V : Type} [Fintype X] [Fintype Y] [AddCommGroup V] [Module ℝ V]
    (m c k : ℕ) (s : ℕ → X → Y → V), (∀ x y, s 0 x y = 0) → VectorSteps s m c →
    VectorHeights s m k →
    BobProtocol (s m) ((C*(Nat.clog 2 (2+m)+c)^3)^(k-1))

end LogRank.Ordered
