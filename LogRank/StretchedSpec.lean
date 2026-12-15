module

public import LogRank.ProductSpec

/-!
# Explicit bounds for sign functions and addition protocols

The exponent is 3/4. Logarithms in the bound are natural. The constant
is numerical and independent of the group and its exponent. Bit costs
are those of the trees and protocols defined in Challenge.
-/
@[expose] public section
noncomputable section
open scoped Classical
namespace LogRank

def stretchedCost (r : ℕ) : ℝ :=
  Real.exp (6 * 10^10 * Real.log (2 * (r : ℝ)) ^ (3/4 : ℝ))

def XorStretched : Prop :=
  ∀ (n : ℕ) (f : Cube n → Bool),
    ∃ k : ℕ, ParityTree f k ∧ (k : ℝ) ≤ stretchedCost (sparsity f)

def AbelianStretched : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (f : G → Bool),
    ∃ k : ℕ, CharacterTree f k ∧ (k : ℝ) ≤ stretchedCost (sparsity f) ∧
      Protocol (fun x y => f (x + y)) (2 * k) ∧
      ((2 * k : ℕ) : ℝ) ≤ 2 * stretchedCost (additionMatrix f).rank

/-- Covers by translates of ordered products of abelian subgroups.
The two private maps may have different covers. -/
def AbelianCoverStretchedOn : Prop :=
  ∀ (G X Y : Type) [Group G] [Fintype G] (a : X → G) (b : Y → G) (l m t s : ℕ),
    ProductCover Abelian a l t → ProductCover Abelian b m s →
    ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (a x * b y)) k ∧
      (k : ℝ) ≤ (Nat.clog 2 t : ℝ) + (Nat.clog 2 s : ℝ) +
        2 * stretchedCost ((productMatrix f).rank ^ (2 * (l + m)))

def AbelianCoverStretched : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (l t : ℕ), ProductCover Abelian (id : G → G) l t →
    ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (x * y)) k ∧
      (k : ℝ) ≤ 2 * (Nat.clog 2 t : ℝ) +
        2 * stretchedCost ((productMatrix f).rank ^ (4 * l))

end LogRank
