module
public import LogRank.TangentChoice.Soft

/-! Paying for clipping, interpolation and the number of levels. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

namespace Span

variable {S k F r : ℝ} {L Lr p N : ℕ} (h : Span S k F L Lr) (v : Levels r F p N)
include h

lemma generous (t : ℕ) : (log S)^4 ≤ allowance S t := by
  have hs := h.positive
  have hy := h.y_pos
  rw [allowance,← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hs]
  push_cast
  linarith only [tower_aux h.logs,mul_le_mul_of_nonneg_right (slope_one t) hy.le]

include v

lemma mean_bound (t : ℕ) : 2*(meanLimit r S+1) ≤ allowance S t := by
  have he : exponent r ≤ log S := by
    linarith only [v.cost,v.bounded,h.first_le,exponent_ge v.dimension]
  have hx : 100 ≤ (log S)^2 := by
    linarith only [h.logs,le_self_pow₀ h.y_one (by decide : (2:ℕ) ≠ 0)]
  apply le_trans _ (h.generous t)
  rw [meanLimit,show 4 = 2*2 from rfl,pow_mul]
  nlinarith only [hx,mul_le_mul_of_nonneg_right he h.y_pos.le]

lemma fee (t : ℕ) :
    bandWidth r S/8 + 1 ≤ allowance S t ∧ (p:ℝ) ≤ allowance S t := by
  have hh := h.mean_bound v t
  have hp := v.bounded.trans h.first_le
  refine ⟨?_,(hp.trans (le_self_pow₀ h.y_one (by decide))).trans (h.generous t)⟩
  rw [meanLimit] at hh
  rw [bandWidth]
  linarith only [hh,one_le_mul_of_one_le_of_one_le (exponent_ge v.dimension) h.y_one]

lemma payment (t : ℕ) :
    2*toll S (allowance S t) + 2*(log (2*(meanLimit r S+1))+7) ≤
      (1+slope t/1000)*log S := by
  have hs := h.positive
  have hy := h.y_pos
  have he := exponent_ge v.dimension
  have h₁ : 0 < 2*(meanLimit r S+1) := by unfold meanLimit; positivity
  have hl := log_le_log h₁ (h.mean_bound v t)
  have hz : 0 < allowance S t := by unfold allowance; positivity
  rw [toll,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_sqrt hs.le,log_pow]
  rw [allowance,log_rpow hs] at hl ⊢
  push_cast
  linarith only [hl,h.logs,log_le_self (by norm_num : (0:ℝ) ≤ 10),
    mul_le_mul_of_nonneg_right (slope_one t) hy.le]

end Span
end LogRank.TangentArity.Cut
