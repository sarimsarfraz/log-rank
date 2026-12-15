module
public import LogRank.TangentChoice.Span

/-! The small-factor loss is absorbed using a fixed arity exponent. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

def allowance (S : ℝ) (t : ℕ) := S^(slope t/10000)

lemma slope_split {u t : ℕ} (hu : 2 ≤ u) (hl : slope t ≤ 10^6 * u) :
    (200:ℝ) * u * ((jump stride ^ t:ℕ):ℝ) ≤ (u:ℝ)^1200 := by
  have h₂ : (2:ℝ) ≤ u := by exact_mod_cast hu
  have hc : (200:ℝ)*(10^6:ℝ)^50 ≤ (u:ℝ)^1149 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) h₂ 1149)
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 1020 ≤ 1149))
    rw [show 1020 = 20*51 from rfl,pow_mul]
    norm_num
  have hi := (index_slope t).trans (pow_le_pow_left₀ (zero_le_one.trans (slope_one _)) hl 50)
  calc
    _ ≤ (200:ℝ)*u*(10^6*u:ℝ)^50 := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = 200*(10^6:ℝ)^50 * (u:ℝ)^51 := by rw [mul_pow,pow_succ (u:ℝ) 50]; ring
    _ ≤ (u:ℝ)^1149 * (u:ℝ)^51 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := (pow_add _ 1149 51).symm

lemma soft_choice {n t u : ℕ} {S : ℝ} (hn : 1000 ≤ log (n:ℝ)) (hu : 2 ≤ u)
    (hs : 1000 ≤ S) (hs' : log S ≤ 2*((jump stride ^ t:ℕ):ℝ)*log (n:ℝ)) :
    S^(100*u) ≤ allowance S t * (n:ℝ)^(u^1200) := by
  have hn' : (1:ℝ) ≤ n := by linarith only [hn,log_le_self (Nat.cast_nonneg (α := ℝ) n)]
  have hs'': 1 ≤ S := by linarith only [hs]
  have hn₀ := zero_lt_one.trans_le hn'
  have hs₀ := zero_lt_one.trans_le hs''
  rcases le_total (10^6 * (u:ℝ)) (slope t) with h|h
  · apply le_trans _ (le_mul_of_one_le_right (by unfold allowance; positivity) (one_le_pow₀ hn'))
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hs'' (by push_cast; linarith only [h])
  · have hv : 1 ≤ allowance S t := one_le_rpow hs'' (by linarith only [slope_one t])
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hv)
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) u),
      mul_le_mul_of_nonneg_right (slope_split hu h) (Real.log_natCast_nonneg n)]
end LogRank.TangentArity.Cut
