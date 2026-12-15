module
public import LogRank.TangentChoice.Logs

/-! Available room between two logarithmic scales. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

def depth (L Lr : ℕ) := 100*(L+Lr+1)

structure Span (S k F : ℝ) (L Lr : ℕ) : Prop where
  scale : 1000 ≤ S
  large : 10^20 ≤ F
  first : F^100 ≤ log S
  base : 2 ≤ k
  second : (log S)^(depth L Lr) ≤ log k

namespace Span

variable {S k F : ℝ} {L Lr : ℕ} (h : Span S k F L Lr)
include h

lemma f_one : 1 ≤ F := by linarith only [h.large]

lemma positive : 0 < S := by linarith only [h.scale]

lemma k_pos : 0 < k := by linarith only [h.base]

lemma first_le : F ≤ log S :=
  (le_self_pow₀ h.f_one (by decide : 100 ≠ (0:ℕ))).trans h.first

lemma logs : 10^20 ≤ log S := h.large.trans h.first_le

lemma y_one : 1 ≤ log S := h.f_one.trans h.first_le

lemma y_pos : 0 < log S := zero_lt_one.trans_le h.y_one

lemma second_le : (log S)^3 ≤ log k :=
  (pow_le_pow_right₀ h.y_one (by unfold depth; omega : 3 ≤ depth L Lr)).trans h.second

lemma cube : (log S)^2 * log S ≤ log k := by rw [← pow_succ]; exact h.second_le

lemma fits {t : ℕ} (ht : (t:ℝ) ≤ 10^10 * F) : S^t ≤ k^(1/100000:ℝ) := by
  have hs := h.positive
  have hk := h.k_pos
  have ht' : (t:ℝ) ≤ (log S)^2 / 100000 := by
    have hh : (10:ℝ)^10 * F ≤ 10^10 * log S :=
      mul_le_mul_of_nonneg_left h.first_le (by norm_num)
    nlinarith only [ht,hh,mul_le_mul_of_nonneg_right h.logs h.y_pos.le]
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hk]
  linarith only [h.cube,mul_le_mul_of_nonneg_right ht' h.y_pos.le]

lemma room : Room k (k^(1/100000:ℝ)) := by
  refine ⟨?_,?_⟩
  · have ht := h.fits (t := 1) (by push_cast; linarith only [h.f_one])
    rw [pow_one] at ht
    linarith only [h.scale,ht]
  · rw [← rpow_mul_natCast h.k_pos.le]
    norm_num

lemma check {r : ℝ} {p N : ℕ} (v : Levels r F p N) :
    2 * exponent r * log S ≤ log k := by
  have he : 2 * exponent r ≤ log S := by
    linarith only [v.cost,v.bounded,h.first_le,exponent_ge v.dimension]
  have ht : 2 * exponent r ≤ (log S)^2 := he.trans (le_self_pow₀ h.y_one (by decide))
  exact (mul_le_mul_of_nonneg_right ht h.y_pos.le).trans h.cube

lemma width_le {r : ℝ} {p N : ℕ} (v : Levels r F p N) :
    bandWidth r S / 8 ≤ log (S^p) := by
  have he := exponent_ge v.dimension
  rw [bandWidth,log_pow]
  linarith only [mul_le_mul_of_nonneg_right v.cost h.y_pos.le,
    one_le_mul_of_one_le_of_one_le he h.y_one]

lemma cost_le {p : ℕ} (hp : (p:ℝ) ≤ F) : log (S^p)+1 ≤ S := by
  rw [log_pow]
  have h₁ : (p:ℝ) * log S ≤ log S ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hp.trans h.first_le) h.y_pos.le
  have h₂ : (2:ℝ) ≤ log S ^ 2 := by
    linarith only [h.logs,le_self_pow₀ h.y_one (by decide : (2:ℕ) ≠ 0)]
  have h₃ : log S ^ 2 + 1 ≤ log S ^ 4 := by
    rw [show 4 = 2*2 from rfl,pow_mul]
    nlinarith only [h₂]
  exact (add_le_add_left h₁ _).trans (h₃.trans (tower h.positive h.logs))

end Span
end LogRank.TangentArity.Cut
