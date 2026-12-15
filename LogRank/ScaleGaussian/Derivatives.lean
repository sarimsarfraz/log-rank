module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring

/-!
# Differentiating the real Gaussian moment generating function
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleGaussian

/-- Successive derivatives at zero of the generating function for a real
centered Gaussian of variance one half. -/
lemma derivative_step (f : ℕ → ℝ → ℝ)
    (hf : ∀ n t, HasDerivAt (f n) (f (n+1) t) t)
    (h₀ : f 0 = fun t => Real.exp (t*t/4)) (n : ℕ) (t : ℝ) :
    2 * f (n+1) t = t * f n t + n * f (n-1) t := by
  induction n generalizing t with
  | zero =>
    have h := hf 0 t
    rw [h₀] at h ⊢
    have h' := h.unique ((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 4).exp)
    rw [h']
    simp only [Pi.mul_apply,Nat.cast_zero]
    ring
  | succ n ih =>
    have hh := (hf (n+1) t).const_mul 2
    rw [show (fun t => 2 * f (n+1) t) = fun t => t * f n t + n * f (n-1) t from funext ih] at hh
    have he := hh.unique (((hasDerivAt_id' t).mul (hf n t)).add
      ((hf (n-1) t).const_mul (n:ℝ)))
    rw [he,Nat.add_sub_cancel,Nat.cast_succ]
    have hk : (n:ℝ)*f (n-1+1) t = (n:ℝ)*f n t := by cases n <;> simp
    rw [hk]
    ring

end LogRank.ScaleGaussian
