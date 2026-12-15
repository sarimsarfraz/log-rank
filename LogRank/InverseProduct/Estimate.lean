module
public import LogRank.InverseProduct.Logarithmic

/-! The explicit communication overhead is absorbed at exponent two thirds. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise


open Real

def scale (r : ℕ) := log (2+(r:ℝ))^(2/3:ℝ)

lemma log_lower (r : ℕ) : 1/2 ≤ log (2+(r:ℝ)) := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at h
  exact (show 1/2 ≤ log 2 by linarith).trans
    (log_le_log (by norm_num) (by simp))

lemma scale_lower (r : ℕ) : 1/2 ≤ scale r := by
  have h := rpow_le_rpow_of_exponent_ge (show (0:ℝ) < 1/2 by norm_num)
    (by norm_num) (show (2/3:ℝ) ≤ 1 by norm_num)
  rw [rpow_one] at h
  exact h.trans (rpow_le_rpow (by norm_num) (log_lower r) (by norm_num))

lemma cube_scale {s r : ℕ} (hs : 0 < s) (hr : s ≤ (r+2)^3) :
    log (2*(s:ℝ))^(2/3:ℝ) ≤ 4 * scale r := by
  have h₁ : (2:ℝ) * s ≤ (2+(r:ℝ))^4 := by
    rw [add_comm r] at hr
    have he : 2*s ≤ (2+r)^4 := by
      rw [show (4:ℕ) = 3+1 from rfl,pow_succ,mul_comm 2 s]
      exact Nat.mul_le_mul hr (by omega)
    exact_mod_cast he
  have h₂ := log_le_log (by positivity) h₁
  rw [log_pow,Nat.cast_ofNat] at h₂
  have h₃ : 1 ≤ (2:ℝ)*s := by exact_mod_cast (show 1 ≤ 2*s by omega)
  have h₄ := rpow_le_rpow (log_nonneg h₃) h₂ (show (0:ℝ) ≤ 2/3 by norm_num)
  have h₅ := (show (0:ℝ) ≤ 1/2 by norm_num).trans (log_lower r)
  rw [mul_rpow (by norm_num) h₅] at h₄
  exact h₄.trans (mul_le_mul_of_nonneg_right
    (rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity))

lemma bits_upper (r : ℕ) : (bits r:ℝ) ≤ 2 * log (2+(r:ℝ)) + 1 := by
  have h := bit_pos r
  have hp : (2:ℝ)^(bits r).pred < 2+r := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 (show 1 < 2+r by omega)
  have hl := log_lt_log (by positivity) hp
  rw [log_pow] at hl
  have he : (bits r:ℝ) = (bits r).pred + (1:ℝ) := by
    exact_mod_cast (Nat.succ_pred_eq_of_pos h).symm
  have h₂ : 1/2 ≤ log 2 := by simpa using log_lower 0
  linarith only [hl,he,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (bits r).pred)]

lemma bitlog_bound (r : ℕ) : log (Nat.clog 2 (4+r):ℝ) ≤ 20 * scale r := by
  have h := log_lower r
  have hu : (Nat.clog 2 (4+r):ℝ) ≤ 8 * log (2+(r:ℝ)) := by
    have h₂ : (Nat.clog 2 (4+r):ℝ) ≤ 2 * (bits r:ℝ) := by
      exact_mod_cast extension_bits r
    linarith [bits_upper r]
  have hp : 0 < Nat.clog 2 (4+r) := Nat.clog_pos (by decide) (by omega)
  refine (log_le_log (Nat.cast_pos.mpr hp) hu).trans ?_
  rw [log_mul (by norm_num) (by linarith)]
  have hd := log_le_rpow_div (show 0 ≤ log (2+(r:ℝ)) by linarith)
    (show (0:ℝ) < 2/3 by norm_num)
  change log (log (2+(r:ℝ))) ≤ scale r / (2/3) at hd
  linarith only [hd,log_le_self (show (0:ℝ) ≤ 8 by norm_num),scale_lower r]

lemma absorb {r C : ℕ} {A : ℝ} (ha : 1 ≤ A) (hc : (C:ℝ) ≤ exp (4*A*scale r)) :
    ((10^81 * (C+1) * (Nat.clog 2 (4+r))^25 : ℕ):ℝ) ≤
      exp (3000 * A * scale r) := by
  have h := scale_lower r
  have hp : 0 < Nat.clog 2 (4+r) := Nat.clog_pos (by decide) (by omega)
  have hpos : 0 < scale r := by linarith
  have hapos : 0 < A := by linarith
  have he : 1 ≤ exp (4*A*scale r) := one_le_exp (by positivity)
  have h₁ : log ((C:ℝ)+1) ≤ 2 + 4*A*scale r := by
    have h₂ := log_le_log (show 0 < (C:ℝ)+1 by positivity)
      (show (C:ℝ)+1 ≤ 2 * exp (4*A*scale r) by linarith)
    rw [log_mul (by norm_num) (by positivity),log_exp] at h₂
    linarith [log_le_self (show (0:ℝ) ≤ 2 by norm_num)]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow]
  push_cast
  have ht : scale r ≤ A*scale r := le_mul_of_one_le_left (by linarith) ha
  linarith only [h,h₁,ht,bitlog_bound r,log_le_self (show (0:ℝ) ≤ 10 by norm_num)]

end LogRank.InverseProduct
