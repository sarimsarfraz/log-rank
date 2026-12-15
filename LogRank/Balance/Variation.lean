module
public import LogRank.Balance.Fields
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Varying the step law

Use the polynomial extension of a convolution power to signed weights.
If the variation is supported on the original alphabet, unreachable
sums stay unreachable. No derivative of x log x at zero is needed.
-/
@[expose] public section
noncomputable section
namespace LogRank.Balance
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {M : Type} [Fintype M] [AddCommMonoid M]

def eval (u : M → ℝ) : ℕ → (M → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => ∑ a, u a * eval u n (fun q => f (a+q))

theorem continuous_eval (n : ℕ) (f : M → ℝ) : Continuous (fun u => eval u n f) := by
  induction n generalizing f with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [eval]
    exact continuous_finsetSum _ fun a _ => (continuous_apply a).mul (ih _)

theorem eval_law (θ : Law M) (n : ℕ) (f : M → ℝ) :
    eval θ n f = (MonoidHeat.walk θ n).E f := by
  induction n generalizing f with
  | zero => simp [eval]
  | succ n ih =>
    rw [eval,MonoidHeat.E_walk_succ]
    simp only [ih,E]

theorem eval_zero (θ : Law M) (u : M → ℝ) (hu : ∀ a, θ a = 0 → u a = 0)
    (n : ℕ) (f : M → ℝ) (hf : ∀ x, 0 ≤ f x) (hz : (MonoidHeat.walk θ n).E f = 0) :
    eval u n f = 0 := by
  induction n generalizing f with
  | zero => simpa [eval] using hz
  | succ n ih =>
    rw [MonoidHeat.E_walk_succ,E] at hz
    rw [eval]
    refine sum_eq_zero fun a ha => ?_
    rcases (θ.nn a).eq_or_lt with h|h
    · rw [hu a h.symm,zero_mul]
    have hl := single_le_sum (f := fun x => θ x *
        (MonoidHeat.walk θ n).E (fun q => f (x+q)))
      (fun x _ => mul_nonneg (θ.nn _) (Law.E_nonneg _ (fun q => hf _))) ha
    rw [hz] at hl
    have he := le_antisymm (nonpos_of_mul_nonpos_right hl h)
      ((MonoidHeat.walk θ n).E_nonneg fun q => hf (a+q))
    rw [ih _ (fun q => hf (a+q)) he, mul_zero]

theorem deriv_eval (u : ℝ → M → ℝ) (v : M → ℝ)
    (h : ∀ a, HasDerivAt (fun t => u t a) (v a) 0) (n : ℕ) (f : M → ℝ) :
    HasDerivAt (fun t => eval (u t) n f)
      ((n:ℝ) * ∑ a, v a * eval (u 0) (n-1) (fun q => f (a+q))) 0 := by
  induction n generalizing f with
  | zero => simpa [eval] using hasDerivAt_const (0:ℝ) (f 0)
  | succ n ih =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, eval]
    have ht := HasDerivAt.fun_sum (u := (univ : Finset M)) (fun a _ =>
      (h a).fun_mul (ih (fun q => f (a+q))))
    convert ht using 1
    rw [sum_add_distrib,add_mul,one_mul,add_comm]
    congr 1
    cases n with
    | zero => simp
    | succ n =>
      simp only [mul_sum,eval, Nat.succ_sub_one]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
        simp only [add_left_comm b a]
        ring

end LogRank.Balance
