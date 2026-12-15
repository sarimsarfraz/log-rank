module
public import LogRank.AlphabetSpec
public import LogRank.StructuralSpec

/-!
# Two private covers with one exchange of cover indices
-/
@[expose] public section
noncomputable section
namespace LogRank
open Real Finset
open scoped Classical

def StructuralGroups : GroupProperty := fun G _ => OnFactors G StructuralFactor

def StructuralCoverTwoThirdsOn : Prop :=
  ∀ (G X Y : Type) [Group G] [Fintype G] (a : X → G) (c : Y → G) (l m t s : ℕ),
    ProductCover StructuralGroups a l t → ProductCover StructuralGroups c m s →
    ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (a x * c y)) k ∧
      (k:ℝ) ≤ (Nat.clog 2 t:ℝ) + (Nat.clog 2 s:ℝ) +
        exp (10^23 * log (2*((productMatrix f).rank:ℝ)^(2*(l+m)))^(2/3:ℝ))

def StructuralCoverTwoThirds : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (l t : ℕ),
    ProductCover StructuralGroups (id : G → G) l t →
    ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
      (k:ℝ) ≤ 2 * (Nat.clog 2 t:ℝ) +
        exp (10^23 * log (2*((productMatrix f).rank:ℝ)^(4*l))^(2/3:ℝ))

def alphabetCoverCost (C : ℝ) (b r l m t s : ℕ) :=
  (Nat.clog 2 t:ℝ) + (Nat.clog 2 s:ℝ) +
    (Nat.clog 2 b:ℝ) * exp (C * log (2*(recodedRank b r:ℝ)^(2*(l+m)))^(2/3:ℝ))

def AlphabetCover (P : GroupProperty) (C : ℝ) : Prop :=
  ∀ (G X Y : Type) [Group G] [Fintype G] (a : X → G) (c : Y → G) (l m t s : ℕ),
    ProductCover P a l t → ProductCover P c m s →
    ∀ (b : ℕ) (f : G → ℂ), (univ.image f).card ≤ b →
    ∃ k : ℕ, ValueProtocol (fun x y => f (a x * c y)) k ∧
      (k:ℝ) ≤ alphabetCoverCost C b (Matrix.of fun x y => f (x*y)).rank l m t s

def RealAlphabetCover (P : GroupProperty) (C : ℝ) : Prop :=
  ∀ (G X Y : Type) [Group G] [Fintype G] (a : X → G) (c : Y → G) (l m t s : ℕ),
    ProductCover P a l t → ProductCover P c m s →
    ∀ (b : ℕ) (f : G → ℝ), (univ.image f).card ≤ b →
    ∃ k : ℕ, ValueProtocol (fun x y => f (a x * c y)) k ∧
      (k:ℝ) ≤ alphabetCoverCost C b (Matrix.of fun x y => f (x*y)).rank l m t s

end LogRank
