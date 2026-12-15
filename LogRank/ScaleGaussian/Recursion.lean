module

public import LogRank.ScaleGaussian.Powers
public import Mathlib.Tactic.LinearCombination

/-!
# Complex integration by parts for polynomial powers
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleGaussian
open MeasureTheory Finset
open scoped Classical NNReal ComplexConjugate

open Complex

lemma predecessor (n : ℕ) (f : ℕ → ℂ) : (n:ℂ)*f (n-1+1) = (n:ℂ)*f n := by
  cases n <;> simp

namespace HalfMoments
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : HalfMoments μ)
include h

lemma start (a b : ℕ) :
    2 * mixed μ 1 0 a b = a * mixed μ 0 0 (a-1) b + I * b * mixed μ 0 0 a (b-1) := by
  rw [h.left_step 0 0]
  simp only [mixed_zero]
  have hh (n : ℕ) : (2:ℂ) * (∫ x, x^(n+1) ∂μ : ℝ) = n * ((∫ x, x^(n-1) ∂μ : ℝ) : ℂ) := by
    exact_mod_cast h.step n
  linear_combination ((∫ x, x^b ∂μ : ℝ) : ℂ) * hh a +
    I * ((∫ x, x^a ∂μ : ℝ) : ℂ) * hh b

omit [IsProbabilityMeasure μ] in
lemma back (m a b : ℕ) :
    (m:ℂ) * (mixed μ 0 (m-1) (a+1) b - I * mixed μ 0 (m-1) a (b+1)) =
      m * mixed μ 0 m a b := by
  rw [← h.right_step]
  exact predecessor m (fun k => mixed μ 0 k a b)

/-- The derivative with respect to the conjugate variable annihilates each
holomorphic factor. The two real identities produce the coefficient two. -/
lemma mixed_recursion (n m a b : ℕ) :
    2 * mixed μ (n+1) m a b =
      a * mixed μ n m (a-1) b + I * b * mixed μ n m a (b-1) +
        2 * m * mixed μ n (m-1) a b := by
  induction n generalizing a b with
  | zero =>
    induction m generalizing a b with
    | zero => simpa using h.start a b
    | succ m ih =>
      have ha := predecessor a (fun k => mixed μ 0 m k b)
      have hb := predecessor b (fun k => mixed μ 0 m a k)
      have hl := ih (a+1) b
      have hr := ih a (b+1)
      rw [h.right_step 1 m a b,h.right_step 0 m (a-1) b,h.right_step 0 m a (b-1)]
      simp only [Nat.add_sub_cancel,Nat.cast_succ] at hl hr ⊢
      linear_combination hl - I * hr - mixed μ 0 m a b * Complex.I_sq - ha +
        I^2 * hb + 2 * h.back m a b
  | succ n ih =>
    have ha := predecessor a (fun k => mixed μ n m k b)
    have hb := predecessor b (fun k => mixed μ n m a k)
    have hl := ih (a+1) b
    have hr := ih a (b+1)
    rw [h.left_step (n+1) m a b,h.left_step n m (a-1) b,h.left_step n m a (b-1),
      h.left_step n (m-1) a b]
    simp only [Nat.add_sub_cancel,Nat.cast_succ] at hl hr
    linear_combination hl + I * hr + mixed μ n m a b * Complex.I_sq - ha - I^2 * hb

end HalfMoments
end LogRank.ScaleGaussian
