module
public import LogRank.DyadicTree.Recursion
public import LogRank.DyadicPrice.Threshold

/-! A uniform square-root logarithmic parity depth bound from the constant-coset hypothesis. -/
@[expose] public section
noncomputable section
namespace LogRank.DyadicTree
open Finset Real
open scoped Classical


/-- Keep the exponent symbolic so this estimate applies to any fixed
power of the dyadic threshold. -/
theorem estimate (A r : ℕ) (hr : 2 ≤ r) :
    8*(1+Dyadic.threshold r ^ A)*log (2*(r:ℝ)) ≤
      exp ((((A+2:ℕ):ℝ)*2026) * √(log (2*(r:ℝ)))) := by
  let L := Dyadic.threshold r
  let x := log (2*(r:ℝ))
  obtain ⟨hL,hx,_⟩ := Dyadic.threshold_bounds hr
  have hp : 0 < L := by unfold L; linarith
  have h₁ : 1 ≤ L := by unfold L; linarith
  have hs : 1/2 ≤ x := log_size_lower (by omega)
  have hs' : 1/2 ≤ √x := by
    apply (le_sqrt (by norm_num) (by linarith : 0 ≤ x)).mpr
    linarith
  have hh : √(672*x) ≤ 26*√x := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 672)]
    exact mul_le_mul_of_nonneg_right (by
      rw [Real.sqrt_le_iff]
      norm_num) (sqrt_nonneg _)
  have hlog : log L ≤ 2026*√x := by
    change log (1000*exp (√(672*x))) ≤ _
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000),hs',hh]
  change 8*(1+L^A)*x ≤ exp ((((A+2:ℕ):ℝ)*2026)*√x)
  calc
    _ ≤ 8*(L^A+L^A)*L := mul_le_mul
      (mul_le_mul_of_nonneg_left (add_le_add (one_le_pow₀ h₁) le_rfl) (by norm_num))
      hx (by linarith) (by positivity)
    _ = (L^A*L)*16 := by ring
    _ ≤ (L^A*L)*L := mul_le_mul_of_nonneg_left (by unfold L; linarith) (by positivity)
    _ = L^(A+2) := by rw [pow_succ,pow_succ]
    _ ≤ _ := by
      rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp,mul_assoc]
      exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)

theorem reduction (h : ∀ r, 2 ≤ r → Constant r ((Dyadic.threshold r)^100139)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Cube n → Bool),
      (QueryAudit.parityDepth f:ℝ) ≤ exp (C * √(log (2*(sparsity f:ℝ)))) := by
  refine ⟨((100139+2:ℕ):ℝ)*2026,by positivity,fun n f => ?_⟩
  by_cases hs : 2 ≤ sparsity f
  · have h₁ := (Dyadic.threshold_bounds hs).1
    have hp : 0 ≤ Dyadic.threshold (sparsity f) := by linarith
    exact (parity (h _ hs) (pow_nonneg hp _) f le_rfl).trans (estimate 100139 _ hs)
  exact (show (QueryAudit.parityDepth f:ℝ) ≤ 1 by
    exact_mod_cast rank_one f (by omega)).trans (one_le_exp (by positivity))

end LogRank.DyadicTree
