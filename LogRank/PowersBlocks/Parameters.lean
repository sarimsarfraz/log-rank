module
public import LogRank.PowersEntropy.ComparisonSpec

/-! Numeric hypotheses for repeated projective tests. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

/-- The logarithmic scale is U. The parameter d bounds the ratio
of the log dimension to U. -/
structure Scale (m : ℕ) (U d : ℝ) : Prop where
  large : 1000 ≤ U
  ratio : 1 ≤ d
  degree : 1 ≤ m
  upper : log (m:ℝ) ≤ U/128

namespace Scale

variable (h : Scale m U d)
include h

lemma pos : 0 < U := by linarith only [h.large]
lemma dpos : 0 < d := by linarith only [h.ratio]
lemma mone : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr h.degree
lemma mpos : 0 < (m:ℝ) := zero_lt_one.trans_le h.mone
lemma mlog : 0 ≤ log (m:ℝ) := log_nonneg h.mone

lemma shrink {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ m) : Scale k U d :=
  ⟨h.large,h.ratio,hk,(log_le_log (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr hu)).trans h.upper⟩

lemma noise :
    exp (U/2) ≤ ((10:ℝ)^8)⁻¹ * exp U * (exp (-U/8)/m)^2 := by
  have hp := h.mpos
  rw [← le_log_iff_exp_le (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_inv,log_pow,log_pow,
    log_div (exp_pos _).ne' hp.ne',log_exp,log_exp]
  push_cast
  linarith only [h.large,h.upper,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]

lemma noise_budget {j : ℕ} (hj : 0 < j) (hj' : log (j:ℝ) ≤ U/8)
    (hn : (N:ℝ) ≤ exp (U/4)) :
    (j:ℝ) * m * 100 * exp (-((10:ℝ)^8)⁻¹ * exp U * (exp (-U/8)/m)^2) ≤
      exp (-U/8)^N := by
  have hm := h.mpos
  have hj₀ : 0 < (j:ℝ) := by positivity
  have hh : (j:ℝ) * m * 100 ≤ exp (U/4) := by
    rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
      log_mul hj₀.ne' hm.ne']
    linarith only [hj',h.upper,h.large,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  have hu := h.pos
  have hq := mul_le_mul_of_nonneg_left hn (show 0 ≤ U/8 by positivity)
  have hb := mul_le_mul_of_nonneg_right (add_one_le_exp (U/4)) (exp_pos (U/4)).le
  rw [← exp_add,show U/4+U/4 = U/2 by ring] at hb
  have hc : 2 ≤ exp (U/4) := by linarith only [h.large,add_one_le_exp (U/4)]
  linarith only [h.noise,hq,hb,hc,mul_le_mul_of_nonneg_left hc hu.le]

lemma split_budget {j : ℕ} (hj : 0 < j) (hj' : log (j:ℝ) ≤ U/8)
    (hn : (N:ℝ) ≤ exp (U/4)) :
    (j:ℝ) * 100 * exp (-((10:ℝ)^8)⁻¹ * exp U * exp (-U/8)^2) ≤ exp (-U/8)^N := by
  simpa only [Nat.cast_one,mul_one,div_one] using (h.shrink le_rfl h.degree).noise_budget hj hj' hn

end Scale
end LogRank.PowersBlocks
