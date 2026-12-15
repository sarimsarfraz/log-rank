module
public import LogRank.Flat.Rectangular
public import LogRank.TwoThirds.Descent
public import LogRank.Stretched

/-!
# Rectangular intervals at exponent three quarters and a transfer to two thirds
-/
@[expose] public section
noncomputable section
namespace LogRank.Flat
open Real
open scoped Classical

theorem rectangular_hankel_stretched (n m : ℕ) (f : ℕ → Bool) :
    ∃ k : ℕ, Protocol (fun (x : Fin n) (y : Fin m) => f (x.val + y.val)) k ∧
      (k:ℝ) ≤ cost 0 1
        (Matrix.of fun (x : Fin n) (y : Fin m) => sign (f (x.val + y.val))).rank :=
  hankel_budget (addition_budget_of_stretched abelian_stretched) n m f

theorem rectangular_toeplitz_stretched (n m : ℕ) (f : ℤ → Bool) :
    ∃ k : ℕ, Protocol (fun (x : Fin n) (y : Fin m) => f ((x.val:ℤ) - y.val)) k ∧
      (k:ℝ) ≤ cost 0 1
        (Matrix.of fun (x : Fin n) (y : Fin m) => sign (f ((x.val:ℤ) - y.val))).rank :=
  toeplitz_budget (addition_budget_of_stretched abelian_stretched) n m f

theorem addition_budget_of_two_thirds (h : SolvableTwoThirds) :
    AdditionBudget twoThirdsCost := by
  refine ⟨twoThirdsCost_mono,fun _ => (exp_pos _).le,?_⟩
  intro G _ _ f
  let g : Multiplicative G → Bool := f ∘ Multiplicative.toAdd
  obtain ⟨k,hp,hk⟩ := h (Multiplicative G) g
  have he : additionMatrix f =
      Matrix.reindex Multiplicative.toAdd Multiplicative.toAdd (productMatrix g) := by
    ext
    rfl
  rw [he,Matrix.rank_reindex]
  exact ⟨k,hp.precomp Multiplicative.ofAdd Multiplicative.ofAdd,hk⟩

theorem boxes_of_two_thirds (h : SolvableTwoThirds)
    (C : ℕ) (ι : Type) [Fintype ι] (n m : ι → ℕ) (f : (ι → ℤ) → Bool)
    (hh : Admissible C (matrix n m f).rank n m) :
    ∃ k : ℕ, Protocol (fun x : Box n => fun y : Box m => f (point x + point y)) k ∧
      (k:ℝ) ≤ boxCost twoThirdsCost C (Fintype.card ι) (matrix n m f).rank :=
  box_budget (addition_budget_of_two_thirds h) hh

theorem squares_of_two_thirds (h : SolvableTwoThirds)
    (ι : Type) [Fintype ι] (n : ι → ℕ) (f : (ι → ℤ) → Bool) :
    ∃ k : ℕ, Protocol (fun x y : Box n => f (point x + point y)) k ∧
      (k:ℝ) ≤ boxCost twoThirdsCost 9 (Fintype.card ι) (matrix n n f).rank :=
  square_budget (addition_budget_of_two_thirds h) n f

theorem hankel_of_two_thirds (h : SolvableTwoThirds) (n m : ℕ) (f : ℕ → Bool) :
    ∃ k : ℕ, Protocol (fun (x : Fin n) (y : Fin m) => f (x.val + y.val)) k ∧
      (k:ℝ) ≤ boxCost twoThirdsCost 0 1
        (Matrix.of fun (x : Fin n) (y : Fin m) => sign (f (x.val + y.val))).rank :=
  hankel_budget (addition_budget_of_two_thirds h) n m f

theorem toeplitz_of_two_thirds (h : SolvableTwoThirds) (n m : ℕ) (f : ℤ → Bool) :
    ∃ k : ℕ, Protocol (fun (x : Fin n) (y : Fin m) => f ((x.val:ℤ) - y.val)) k ∧
      (k:ℝ) ≤ boxCost twoThirdsCost 0 1
        (Matrix.of fun (x : Fin n) (y : Fin m) => sign (f ((x.val:ℤ) - y.val))).rank :=
  toeplitz_budget (addition_budget_of_two_thirds h) n m f

end LogRank.Flat
