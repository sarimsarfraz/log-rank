module
public import LogRank.ProductSpec
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable

/-!
# Communication over finite solvable groups

The rank is that of the full real sign matrix (f(xy)) on G × G.
The bound is uniform in the group and its derived length. There are
no assumptions on the sizes of irreducible images or on the exponent.
-/
@[expose] public section
noncomputable section
namespace LogRank
open Real

def solvableCost (r : ℕ) := exp (10^15 * log (2*(r:ℝ)) ^ (3/4:ℝ))

def SolvableStretched : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G] (f : G → Bool),
    ∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧
      (n:ℝ) ≤ solvableCost (productMatrix f).rank

def NilpotentStretched : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsNilpotent G] (f : G → Bool),
    ∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧
      (n:ℝ) ≤ solvableCost (productMatrix f).rank

def SolvableCoset : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G] (f : G → Bool),
    ∃ (g : G) (H : Subgroup G), (∀ x : H, f (g*x) = f g) ∧
      log (H.index:ℝ) / log 2 ≤ solvableCost (productMatrix f).rank

def SolvableGroups : GroupProperty := fun G _ => Group.IsSolvable G

def SolvableCoverStretchedOn : Prop :=
  ∀ (G X Y : Type) [Group G] [Fintype G] (a : X → G) (b : Y → G) (l m t s : ℕ),
    ProductCover SolvableGroups a l t → ProductCover SolvableGroups b m s →
    ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (a x * b y)) k ∧
      (k : ℝ) ≤ (Nat.clog 2 t : ℝ) + (Nat.clog 2 s : ℝ) +
        solvableCost ((productMatrix f).rank ^ (2 * (l + m)))

def SolvableCoverStretched : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (l t : ℕ),
    ProductCover SolvableGroups (id : G → G) l t →
    ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (x * y)) k ∧
      (k : ℝ) ≤ 2 * (Nat.clog 2 t : ℝ) +
        solvableCost ((productMatrix f).rank ^ (4 * l))

end LogRank
