module
public import LogRank.Fractional.Sparse.Containers
public import LogRank.Fractional.Domain.Bounds

/-!
# Quantitative dependence on the popularity threshold
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Sparse
open Finset Margin Bounds Real

def scale (δ : ℝ) := (δ⁻¹)^4 * log (2/δ)
def work (r : ℕ) (δ : ℝ) := scale δ * log (2*(r:ℝ))

lemma clog_le {n : ℕ} (hn : 0 < n) : (Nat.clog 2 n:ℝ) ≤ 2 * log (n:ℝ) + 1 := by
  by_cases h : 1 < n
  · have hc := Nat.clog_pos (by decide : 1 < 2) h
    have hp : (2:ℝ) ^ (Nat.clog 2 n).pred < n := by
      exact_mod_cast Nat.pow_pred_clog_lt_self 2 h
    have hl := log_lt_log (by positivity) hp
    rw [log_pow] at hl
    have he : (Nat.clog 2 n : ℝ) = (Nat.clog 2 n).pred + (1:ℝ) := by
      exact_mod_cast (Nat.succ_pred_eq_of_pos hc).symm
    have ht := log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
    rw [log_inv] at ht
    have hh : 1/2 ≤ log 2 := by linarith only [ht]
    linarith only [hl,he,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (Nat.clog 2 n).pred)]
  simp [show n = 1 by omega]

variable {δ : ℝ} {r : ℕ} (hd : 0 < δ) (hu : δ ≤ 1)
include hd hu

lemma scale_components : 1/2 ≤ scale δ ∧ log 2 ≤ scale δ ∧ log δ⁻¹ ≤ scale δ := by
  have hi := (one_le_inv₀ hd).mpr hu
  have ht := Size.log_components (r := 1) le_rfl hi
  have hl : Size.L 1 δ⁻¹ = log (2/δ) := by simp [Size.L,div_eq_mul_inv]
  have he : Size.L 1 δ⁻¹ ≤ scale δ := by
    rw [scale,← hl]
    exact le_mul_of_one_le_left (Size.pos le_rfl hi).le (one_le_pow₀ hi)
  exact ⟨(Size.half le_rfl hi).trans he,ht.1.trans he,ht.2.2.trans he⟩

lemma scale_pos : 0 < scale δ := by linarith only [(scale_components hd hu).1]

lemma expansion_log : log (expansion δ) ≤ 136 * (δ⁻¹)^2 * log (2/δ) := by
  have hi := (one_le_inv₀ hd).mpr hu
  have hq := Size.log_components (r := 1) le_rfl hi
  have hl : Size.L 1 δ⁻¹ = log (2/δ) := by simp [Size.L,div_eq_mul_inv]
  have ht := hq.1.trans_eq hl
  have hw := hq.2.2.trans_eq hl
  have hpos := (Size.pos le_rfl hi).trans_eq hl
  have hm : log (δ/4)⁻¹ ≤ 2 * log (2/δ) := by
    rw [log_inv,log_div hd.ne' (by norm_num),show (4:ℝ)=2^2 by norm_num, log_pow]
    rw [log_inv] at hw
    norm_num
    have hv : log δ ≤ 0 := log_nonpos hd.le hu
    rw [log_div (by norm_num) hd.ne']
    linarith only [hv]
  have hp := log_nonneg ((one_le_inv₀ (by positivity : 0 < δ/4)).mpr (by linarith))
  have he := mul_le_mul (rounds_le hd hu) hm hp (by positivity)
  rw [expansion,log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  have hx := le_mul_of_one_le_left hpos.le (one_le_pow₀ (n := 2) hi)
  linarith only [he,hw,hx]

lemma colCap_log : log (colCap δ) ≤ 9000 * scale δ := by
  have hi := (one_le_inv₀ hd).mpr hu
  have h₁ : 1 ≤ expansion δ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hi)
    (one_le_pow₀ ((one_le_inv₀ (by positivity : 0 < δ/4)).mpr (by linarith)))
  have he := mul_le_mul (rounds_le hd hu) (expansion_log hd hu) (log_nonneg h₁) (by positivity)
  have ht := (scale_components hd hu).2.1
  have hs := scale_pos hd hu
  have hx := zero_lt_one.trans_le h₁
  rw [colCap,log_mul (by norm_num) (by positivity),log_pow]
  unfold scale at *
  linarith only [he,ht,hs]

lemma cover_log : log (coverCap δ:ℝ) ≤ 20000 * scale δ := by
  have hi := (one_le_inv₀ hd).mpr hu
  have h₁ : 1 ≤ expansion δ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hi)
    (one_le_pow₀ ((one_le_inv₀ (by positivity : 0 < δ/4)).mpr (by linarith)))
  have h₂ : 1 ≤ colCap δ := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h₁)
  have hp := zero_lt_one.trans_le h₂
  have hh : 1 ≤ 2 * (δ⁻¹)^2 * (colCap δ)^2 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hi)) (one_le_pow₀ h₂)
  refine (log_ceil hh).trans ?_
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_pow]
  push_cast
  linarith only [(scale_components hd hu).2.1,(scale_components hd hu).2.2,
    colCap_log hd hu,scale_pos hd hu]

variable (hr : 1 ≤ r)
include hr

omit hu in
lemma core_bound : core r (coverage δ) ≤ 8 * (δ⁻¹)^4 * log (2 * (r:ℝ) / δ) := by
  have hr' := Nat.one_le_cast (α := ℝ) |>.mpr hr
  have h₁ : log (2 / δ) ≤ log (2 * (r:ℝ) / δ) :=
    log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hd.le)
  have he : 2 * (r:ℝ) / coverage δ = 2 / δ * (2 * (r:ℝ) / δ) := by
    unfold coverage
    field_simp
  have hf : (coverage δ)⁻¹^2 = 4 * (δ⁻¹)^4 := by
    unfold coverage
    field_simp
    ring
  rw [core,he,hf,log_mul (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (δ⁻¹)^4)]

lemma work_parts : scale δ ≤ 2 * work r δ ∧ 1/4 ≤ work r δ ∧
    core r (coverage δ) ≤ 32 * work r δ := by
  have hm : 1/2 ≤ log (2 * (r:ℝ)) := by simpa [Size.L] using Size.half hr le_rfl
  have hl : 1/2 ≤ log (2 / δ) := by
    simpa [Size.L,div_eq_mul_inv] using Size.half (r := 1) le_rfl ((one_le_inv₀ hd).mpr hu)
  have hs := (scale_components hd hu).1
  have hw := mul_le_mul_of_nonneg_left hm (scale_pos hd hu).le
  have hx : scale δ ≤ 2 * work r δ := by unfold work; linarith only [hw]
  refine ⟨hx,by linarith only [hs,hx],(core_bound hd hr).trans ?_⟩
  have he : log (2*(r:ℝ)/δ) = log (2*(r:ℝ)) + log δ⁻¹ := by
    rw [div_eq_mul_inv,log_mul (by positivity) (by positivity)]
  have hn : 0 ≤ log (2 * (r:ℝ)) := by linarith only [hm]
  have ht : log δ⁻¹ ≤ log (2/δ) := log_le_log (by positivity)
    (by rw [div_eq_mul_inv]; exact le_mul_of_one_le_left (by positivity) (by norm_num))
  rw [he]
  unfold work scale at *
  linarith only [hx,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (δ⁻¹)^4),
    mul_le_mul_of_nonneg_right hl (show 0 ≤ (δ⁻¹)^4 * log (2*r) by positivity)]

end LogRank.Fractional.Sparse
