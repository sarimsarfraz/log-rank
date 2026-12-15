module
public import LogRank.SimpleDegree.Column
public import LogRank.SimpleDegree.Torus

/-! Numerical degree and order estimates without classification. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical Matrix ComplexConjugate

variable {n F ι : Type} [Fintype n] [DecidableEq n] [Field F] [Fintype ι] [DecidableEq ι]


lemma half_log {a : ℕ} (h : 2 ≤ a) : (1:ℝ)/2 ≤ log (a:ℝ) := by
  refine half_le_log_two.trans (log_le_log (by norm_num) ?_)
  exact_mod_cast h

/-- The bounds q−1 ≤ 2d and q^(n−2) ≤ d suffice. -/
theorem size_log {m q d : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (hd : 1 ≤ d)
    (ht : q - 1 ≤ 2*d) (hc : q^(m-2) ≤ d) :
    (m:ℝ)^2 * log (q:ℝ) ≤ 18 * log (2*(d:ℝ))^2 := by
  have h₀ : 1/2 ≤ log (2*(d:ℝ)) := by
    simpa using (half_log (a := 2*d) (by omega))
  rcases hm.eq_or_lt with rfl|h
  · have hq' : (q:ℝ) ≤ (2*(d:ℝ))^2 := by
      exact_mod_cast (show q ≤ (2*d)^2 by nlinarith [show q ≤ 2*d+1 by omega])
    have hi := log_le_log (by positivity) hq'
    rw [log_pow] at hi
    norm_num at hi ⊢
    nlinarith
  have hc' := log_le_log (by positivity) (Nat.cast_le.mpr hc : (↑(q^(m-2)):ℝ) ≤ d)
  rw [Nat.cast_pow,log_pow,Nat.cast_sub hm,Nat.cast_two] at hc'
  have hq' := half_log hq
  have hmd : 3 ≤ (m:ℝ) := by exact_mod_cast (show 3 ≤ m from h)
  have hd' : log (d:ℝ) ≤ log (2*(d:ℝ)) :=
    log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hbound : (m:ℝ)*log (q:ℝ) ≤ 3*log (2*(d:ℝ)) := by
    nlinarith [log_natCast_nonneg q]
  have hn : 0 ≤ (m:ℝ)*log (q:ℝ) := mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  have hh := pow_le_pow_left₀ hn hbound 2
  have hl : log (q:ℝ) ≤ 2*log (q:ℝ)^2 := by nlinarith
  nlinarith only [hh,mul_le_mul_of_nonneg_left hl (sq_nonneg (m:ℝ))]

/-- Counting ambient matrices suffices for the upper bound. -/
theorem sl_size [Finite F] :
    Nat.card (Matrix.SpecialLinearGroup n F) ≤ Nat.card F ^ (Fintype.card n)^2 := by
  have hh := Nat.card_le_card_of_injective
    (fun x : Matrix.SpecialLinearGroup n F => (x : Matrix n n F)) Subtype.val_injective
  rwa [Nat.card_congr Matrix.of.symm,Nat.card_fun,Nat.card_fun,← pow_mul,
    Nat.card_eq_fintype_card (α := n),← sq] at hh

end LogRank.SimpleDegree
