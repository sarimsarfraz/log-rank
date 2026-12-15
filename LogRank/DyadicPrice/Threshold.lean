module
public import LogRank.DyadicPrice.Main

/-! Taking log L proportional to the square root of log sparsity. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {L : ℝ} {r : ℕ}

/-- A concrete choice with log L of order the square root of log sparsity. -/
def threshold (r : ℕ) : ℝ := 1000 * exp (√(672 * log (2*(r:ℝ))))

lemma threshold_bounds (hr : 2 ≤ r) :
    1000 ≤ threshold r ∧ log (2*(r:ℝ)) ≤ threshold r ∧
      672*log (2*(r:ℝ)) ≤ log (threshold r)^2 := by
  have h₀ : 0 ≤ log (2*(r:ℝ)) := by linarith [log_two_le r (by omega)]
  let t := √(672*log (2*(r:ℝ)))
  have ht : 0 ≤ t := sqrt_nonneg _
  have hs : t^2 = 672*log (2*(r:ℝ)) := Real.sq_sqrt (by positivity)
  have h₁ := one_le_exp ht
  have h₂ := quadratic_le_exp_of_nonneg ht
  change 1000 ≤ 1000 * exp t ∧ _ ≤ 1000 * exp t ∧ _ ≤ log (1000 * exp t)^2
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
  refine ⟨by linarith only [h₁],by linarith only [h₂,h₀,ht,hs],?_⟩
  rw [← hs]
  exact pow_le_pow_left₀ ht (le_add_of_nonneg_left (log_nonneg (by norm_num))) _

lemma budget_le (hL : 1000 ≤ L) (hr : 672*log (2*(r:ℝ)) ≤ log L^2) :
    budget r L ≤ L := by
  have hp : 0 < L := by linarith
  have h₂ : 2 ≤ log L := by
    have h := log_le_log (show (0:ℝ) < 2^4 by norm_num) (show 2^4 ≤ L by linarith)
    rw [log_pow] at h
    push_cast at h
    linarith only [h,Family.half_log]
  have hl : 0 < log L := by linarith only [h₂]
  rw [budget,← log_le_log_iff (exp_pos _) hp,log_exp,← le_sub_iff_add_le',div_le_iff₀ hl]
  linarith only [hr,mul_le_mul_of_nonneg_right h₂ hl.le]

lemma mass_or_small {x z : ℝ} (hz : 0 < z) (hp : 0 < L)
    (h : (1-x)/z ≤ 64/L^6) :
    1-x ≤ 1/L^2 ∨ 1/z ≤ 64/L^4 := by
  by_cases hb : 1-x ≤ 1/L^2
  · exact Or.inl hb
  have hh := (div_le_div_of_nonneg_right (le_of_not_ge hb) hz.le).trans h
  right
  field_simp at hh ⊢
  linarith only [hh]

end LogRank.Dyadic
