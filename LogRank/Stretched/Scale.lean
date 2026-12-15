module
public import LogRank.Stretched.Events

/-! Quantitative parameters of the posterior experiment. -/
@[expose] public section
noncomputable section
namespace LogRank.Stretched
open Finset Real
open scoped Classical

/-- Natural logs. The lower bound on n buys a posterior product approximation,
and the upper bound keeps the collection of candidate parent sets small. -/
structure Scale (d D n : ℕ) (K L : ℝ) : Prop where
  hd : 1 ≤ d
  hD : D = 10^9 * d
  hL : L = 10^4 * (D:ℝ)^3
  hK : 10^15 * (D:ℝ)^3 ≤ log K
  hk : 1 ≤ K
  hn₀ : exp (100*(D:ℝ)^2) ≤ n
  hn : (n:ℝ) ≤ exp (110*(D:ℝ)^2)

theorem absorb_exp {c a b : ℝ} (h : a + c ≤ b + 1) :
    c * exp a ≤ exp b := by
  calc
    _ ≤ exp (b-a) * exp a := mul_le_mul_of_nonneg_right
      (le_trans (by linarith : c ≤ b-a+1) (add_one_le_exp _)) (exp_pos _).le
    _ = _ := by rw [← exp_add,sub_add_cancel]

theorem absorb_exp_lt {c a b : ℝ} (h : a + c < b + 1) :
    c * exp a < exp b := by
  calc
    _ < exp (b-a) * exp a := mul_lt_mul_of_pos_right
      (lt_of_lt_of_le (by linarith : c < b-a+1) (add_one_le_exp _)) (exp_pos _)
    _ = _ := by rw [← exp_add,sub_add_cancel]

namespace Scale
variable {d D n : ℕ} {K L : ℝ} (h : Scale d D n K L)

include h

theorem d1 : (1:ℝ) ≤ d := Nat.one_le_cast.mpr h.hd

theorem dD : (D:ℝ) = 10^9 * (d:ℝ) := by rw [h.hD]; push_cast; norm_num

theorem D1 : (1:ℝ) ≤ D := by linarith only [h.d1,h.dD]

theorem D2 : (D:ℝ) ≤ (D:ℝ)^2 := by nlinarith only [h.D1]

theorem D3 : (D:ℝ)^2 ≤ (D:ℝ)^3 := by
  simpa [pow_succ] using mul_le_mul_of_nonneg_right h.D2 (Nat.cast_nonneg D : (0:ℝ) ≤ D)

theorem D4 : (D:ℝ)^3 ≤ (D:ℝ)^4 := by
  simpa [pow_succ] using mul_le_mul_of_nonneg_right h.D3 (Nat.cast_nonneg D : (0:ℝ) ≤ D)

theorem L1 : 10000 ≤ L := by linarith only [h.hL,h.D1,h.D2,h.D3]

theorem Lpos : 0 < L := by linarith only [h.L1]

theorem Kpos : 0 < K := zero_lt_one.trans_le h.hk

theorem KL : 10^11 * L ≤ log K := by linarith only [h.hL,h.hK]

theorem logK : 1000 ≤ log K := by linarith only [h.KL,h.L1]

theorem n_two : 2 ≤ n := by
  have hr : (2:ℝ) ≤ n := by
    linarith only [h.hn₀, add_one_le_exp (100*(D:ℝ)^2),h.D1,h.D2]
  exact_mod_cast hr

theorem npos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := h.n_two; omega)

theorem logn : log (n:ℝ) ≤ 110 * (D:ℝ)^2 := (log_le_iff_le_exp h.npos).mpr h.hn

theorem lognL : log (n:ℝ) ≤ L/80 := by linarith only [h.logn,h.hL,h.D3,sq_nonneg (D:ℝ)]

theorem nL : (n:ℝ) ≤ exp (L/80) := (log_le_iff_le_exp h.npos).mp h.lognL

theorem two_n : log (2*(n:ℝ)) ≤ 111 * (D:ℝ)^2 := by
  rw [log_mul (by norm_num) h.npos.ne']
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),h.logn,h.D1,h.D2]

theorem budget : 1000 * (d:ℝ) * log (2*(n:ℝ)) ≤ L/16 := by
  have hh := mul_le_mul_of_nonneg_left h.two_n (Nat.cast_nonneg d)
  have he := congrArg (fun z : ℝ => z * (D:ℝ)^2) h.dD
  linarith only [hh,he,h.hL,show (0:ℝ) ≤ (D:ℝ)^3 by positivity]

theorem size : 10000 * (n:ℝ)^2 * d ≤ K ^ (1/20:ℝ) := by
  have hd : 0 < (d:ℝ) := zero_lt_one.trans_le h.d1
  rw [rpow_def_of_pos h.Kpos, ← log_le_iff_le_exp (by have := h.npos; positivity),
    log_mul (by have := h.npos; positivity) hd.ne',
    log_mul (by norm_num) (by have := h.npos; positivity),log_pow]
  push_cast
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10000),
    log_le_sub_one_of_pos hd,h.dD,h.D2,h.D3,h.hL,h.lognL,h.KL,h.L1]

theorem irregular : 2 * (n:ℝ) * K ^ (-(d:ℝ)) ≤ exp (-10*L) := by
  have hn := h.npos
  rw [rpow_def_of_pos h.Kpos, ← log_le_iff_le_exp (by positivity),
    log_mul (by positivity) (exp_pos _).ne',log_exp]
  have he := mul_le_mul_of_nonneg_left h.d1 (log_nonneg h.hk)
  linarith only [he,h.two_n,h.D3,h.hL,h.KL,h.L1]

theorem threshold : K ^ (-(1/100:ℝ)) ≤ exp (-10*L) := by
  rw [rpow_def_of_pos h.Kpos,exp_le_exp]
  linarith only [h.KL,h.L1]

theorem truncation : 10*L ≤ log K / 10 := by linarith only [h.KL,h.L1]

theorem weak_scale : K ^ (-(1/50:ℝ)) ≤ exp (-100*L) := by
  rw [rpow_def_of_pos h.Kpos,exp_le_exp]
  linarith only [h.KL,h.L1]

theorem atom : 1 / K ≤ exp (-100*L) := by
  rw [one_div, ← exp_log h.Kpos, ← exp_neg,exp_le_exp]
  linarith only [h.KL,h.L1]

end Scale
end LogRank.Stretched
