module
public import LogRank.TwoThirds
public import LogRank.Flat.Faster
public import LogRank.Fractional.Protocol

/-!
# Partial sign matrices at exponent two thirds

All the ranks in the output bounds are the ranks on the indicated
input sets. In the product theorem the popularity hypothesis covers
the entire ambient group, with no missing products.
-/
@[expose] public section
noncomputable section
namespace LogRank.Flat
open Real
open scoped Classical

theorem boxes_two_thirds
    (C : ℕ) (ι : Type) [Fintype ι] (n m : ι → ℕ) (f : (ι → ℤ) → Bool)
    (hh : Admissible C (matrix n m f).rank n m) :
    ∃ k : ℕ, Protocol (fun x : Box n => fun y : Box m => f (point x + point y)) k ∧
      (k:ℝ) ≤ boxCost twoThirdsCost C (Fintype.card ι) (matrix n m f).rank :=
  box_budget (addition_budget_of_two_thirds solvable_two_thirds) hh

theorem squares_two_thirds
    (ι : Type) [Fintype ι] (n : ι → ℕ) (f : (ι → ℤ) → Bool) :
    ∃ k : ℕ, Protocol (fun x y : Box n => f (point x + point y)) k ∧
      (k:ℝ) ≤ boxCost twoThirdsCost 9 (Fintype.card ι) (matrix n n f).rank :=
  square_budget (addition_budget_of_two_thirds solvable_two_thirds) n f

theorem hankel_two_thirds (n m : ℕ) (f : ℕ → Bool) :
    ∃ k : ℕ, Protocol (fun (x : Fin n) (y : Fin m) => f (x.val + y.val)) k ∧
      (k:ℝ) ≤ boxCost twoThirdsCost 0 1
        (Matrix.of fun (x : Fin n) (y : Fin m) => sign (f (x.val + y.val))).rank :=
  hankel_budget (addition_budget_of_two_thirds solvable_two_thirds) n m f

theorem toeplitz_two_thirds (n m : ℕ) (f : ℤ → Bool) :
    ∃ k : ℕ, Protocol (fun (x : Fin n) (y : Fin m) => f ((x.val:ℤ) - y.val)) k ∧
      (k:ℝ) ≤ boxCost twoThirdsCost 0 1
        (Matrix.of fun (x : Fin n) (y : Fin m) => sign (f ((x.val:ℤ) - y.val))).rank :=
  toeplitz_budget (addition_budget_of_two_thirds solvable_two_thirds) n m f

end LogRank.Flat

namespace LogRank.Fractional
open Finset Matrix Real
open scoped Classical

variable {G : Type} [Group G] [Fintype G] [Group.IsSolvable G] {δ : ℝ}

theorem full_popular_two_thirds (f : G → Bool) (A B : Finset G)
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (hc : ∀ z, δ * (Fintype.card G:ℝ) ≤ ((representations A B z).card:ℝ)) :
    ∃ n : ℕ, Protocol (fun x : A => fun y : B => f (x.val*y.val)) n ∧
      (n:ℝ) ≤ exp (10^17 * (49 * (δ⁻¹)^2 * log
        (2 * (rankOn (productMatrix f) A B:ℝ) / δ)) ^ (2/3:ℝ)) :=
  full_popular_protocol f A B hd hd' hc (by positivity) (by positivity)
    (solvable_two_thirds G f)

end LogRank.Fractional
