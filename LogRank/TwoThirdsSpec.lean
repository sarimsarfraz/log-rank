module
public import LogRank.SolvableSpec
public import LogRank.RangeSpec

/-!
# Bounds with exponent two thirds for solvable multiplication matrices

The rank is that of the full matrix on G × G over the indicated field.
The bound is uniform in the group and its derived length. There are
no assumptions on the sizes of irreducible images or on the exponent.
-/
@[expose] public section
noncomputable section
namespace LogRank
open Real
open scoped Classical

def twoThirdsCost (r : ℕ) := exp (10^17 * log (2*(r:ℝ)) ^ (2/3:ℝ))

def SolvableTwoThirds : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G] (f : G → Bool),
    ∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧
      (n:ℝ) ≤ twoThirdsCost (productMatrix f).rank

def NilpotentTwoThirds : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsNilpotent G] (f : G → Bool),
    ∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧
      (n:ℝ) ≤ twoThirdsCost (productMatrix f).rank

def SolvableCosetTwoThirds : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G] (f : G → Bool),
    ∃ (g : G) (H : Subgroup G), (∀ x : H, f (g*x) = f g) ∧
      log (H.index:ℝ) / log 2 ≤ twoThirdsCost (productMatrix f).rank

def twoThirdsValueCost (b r : ℕ) : ℝ :=
  b * exp (10^17 * (((b:ℝ) + 2) * log (2 * ((r:ℝ) + 1))) ^ (2/3:ℝ))

def SolvableComplexTwoThirds : Prop :=
  ∀ (b : ℕ) (G : Type) [Group G] [Fintype G] [Group.IsSolvable G] (f : G → ℂ),
    (Finset.univ.image f).card ≤ b →
      ∃ k : ℕ, ValueProtocol (fun x y => f (x*y)) k ∧
        (k:ℝ) ≤ twoThirdsValueCost b (Matrix.of fun x y => f (x*y)).rank

def SolvableRealTwoThirds : Prop :=
  ∀ (b : ℕ) (G : Type) [Group G] [Fintype G] [Group.IsSolvable G] (f : G → ℝ),
    (Finset.univ.image f).card ≤ b →
      ∃ k : ℕ, ValueProtocol (fun x y => f (x*y)) k ∧
        (k:ℝ) ≤ twoThirdsValueCost b (Matrix.of fun x y => f (x*y)).rank

def SolvableCoverTwoThirdsOn : Prop :=
  ∀ (G X Y : Type) [Group G] [Fintype G] (a : X → G) (b : Y → G) (l m t s : ℕ),
    ProductCover SolvableGroups a l t → ProductCover SolvableGroups b m s →
    ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (a x * b y)) k ∧
      (k : ℝ) ≤ (Nat.clog 2 t : ℝ) + (Nat.clog 2 s : ℝ) +
        twoThirdsCost ((productMatrix f).rank ^ (2 * (l + m)))

def SolvableCoverTwoThirds : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (l t : ℕ),
    ProductCover SolvableGroups (id : G → G) l t →
    ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (x * y)) k ∧
      (k : ℝ) ≤ 2 * (Nat.clog 2 t : ℝ) +
        twoThirdsCost ((productMatrix f).rank ^ (4 * l))

end LogRank
