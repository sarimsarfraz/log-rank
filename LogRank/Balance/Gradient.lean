module
public import LogRank.Balance.Variation

/-! The entropy derivative for walks with a fixed support. -/
@[expose] public section
noncomputable section
namespace LogRank.Balance
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {M : Type} [Fintype M] [AddCommMonoid M]

def entropy (u : M → ℝ) (n : ℕ) : ℝ :=
  ∑ x, negMulLog (eval u n fun y => if y = x then 1 else 0)

theorem entropy_law (θ : Law M) (n : ℕ) :
    entropy θ n = (MonoidHeat.walk θ n).H := by
  simp only [entropy,eval_law,E_indicator]
  simp only [negMulLog_eq_neg,H,E,sum_neg_distrib]

theorem continuous_entropy (n : ℕ) : Continuous (fun u : M → ℝ => entropy u n) :=
  continuous_finsetSum _ fun _ _ => continuous_negMulLog.comp (continuous_eval n _)

theorem deriv_summand {u : ℝ → ℝ} {v : ℝ} (h : HasDerivAt u v 0)
    (hz : u 0 = 0 → ∀ t, u t = 0) :
    HasDerivAt (fun t => negMulLog (u t)) ((-log (u 0) - 1) * v) 0 := by
  by_cases hu : u 0 = 0
  · have h' := funext (hz hu)
    rw [h'] at h ⊢
    have hv := h.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
    rw [hv,mul_zero]
    exact hasDerivAt_const _ _
  exact (hasDerivAt_negMulLog hu).comp 0 h

theorem deriv_entropy {u : ℝ → M → ℝ} (θ : Law M) (v : M → ℝ)
    (he : u 0 = θ) (h : ∀ a, HasDerivAt (fun t => u t a) (v a) 0)
    (hs : ∀ t a, θ a = 0 → u t a = 0) (n : ℕ) :
    HasDerivAt (fun t => entropy (u t) (n+1))
      (((n:ℝ)+1) * ∑ a, v a * ((MonoidHeat.walk θ n).E fun q =>
          -log (MonoidHeat.walk θ (n+1) (a+q)) - 1)) 0 := by
  let f (x y : M) : ℝ := if y = x then 1 else 0
  have hz (x : M) (hx : eval (u 0) (n+1) (f x) = 0) (t : ℝ) :
      eval (u t) (n+1) (f x) = 0 := by
    rw [he, eval_law] at hx
    exact eval_zero θ (u t) (hs t) _ _ (by intro y; unfold f; split <;> simp) hx
  have hh := HasDerivAt.fun_sum (u := (univ : Finset M)) fun x _ =>
    deriv_summand (deriv_eval u v h (n+1) (f x)) (hz x)
  convert hh using 1
  · rfl
  simp only [he,Nat.succ_sub_one,Nat.cast_succ,eval_law,f,E_indicator,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [E,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
  ring

end LogRank.Balance
