module
public import LogRank.DyadicNoise.Basic

/-! A variational upper bound on a restricted exponential sum. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Weights
open Entropy Entropy.Law Finset Real
open scoped Classical

open LogRank.Dyadic

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

/-- A bound on every supported competitor controls the partition sum
on the same set. The empty set needs no competitor. -/
theorem masked_gibbs (S : Finset A) (f : A → ℝ) (C : ℝ)
    (h : ∀ X : Law A, (∀ x, 0 < X x → x ∈ S) → X.H + X.E f ≤ C) :
    ∑ x ∈ S, exp (f x) ≤ exp C := by
  let t := ∑ x ∈ S, exp (f x)
  rcases le_or_gt t 0 with ht|ht
  · exact ht.trans (exp_pos C).le
  let X : Law A := {
    mass := fun x => (if x ∈ S then exp (f x) else 0) / t
    nn := fun x => div_nonneg (by split <;> positivity) ht.le
    total := by
      rw [← sum_div,← sum_filter]
      have he : univ.filter (· ∈ S) = S := by ext; simp
      rw [he]
      exact div_self ht.ne' }
  have hs (x) (hx : 0 < X x) : x ∈ S := by
    by_contra he
    simp [X,he] at hx
  have he : X.E (fun x => log (X x)) = X.E f - log t := by
    rw [← X.E_const (log t),← E_sub]
    refine X.E_congr fun x hx => ?_
    change log ((if x ∈ S then exp (f x) else 0)/t) = _
    rw [ite_eq_left (hs x hx),log_div (exp_pos _).ne' ht.ne',log_exp]
  have hh := h X hs
  rw [H,he] at hh
  exact (log_le_iff_le_exp ht).mp (by linarith)

end LogRank.Park.Weights
