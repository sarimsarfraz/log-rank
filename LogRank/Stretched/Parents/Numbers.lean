module

public import LogRank.Stretched.Scale

/-!
# Numerical bounds for the hidden-position argument

Only a few inequalities among the parameters are needed. In particular
the choice of L and the number of inputs can vary within these limits.
-/
@[expose] public section
noncomputable section
namespace LogRank.Stretched.Parents
open Finset Real
open scoped Classical

/-- The two applications of the entropy bound have different list costs t. -/
structure Limits (d : ℕ) (K L n t : ℝ) : Prop where
  hk : 1 ≤ K
  hsize : 10000 * n^2 * (d:ℝ) ≤ K ^ (1/20:ℝ)
  hirreg : 2 * n * K ^ (-(d:ℝ)) ≤ exp (-2*L) / 2
  hthreshold : K ^ (-(1/100:ℝ)) ≤ exp (-2*L) / 2
  ht : 0 < t
  htL : t ≤ log K / 10
  hcost : 1000 * (d:ℝ) * log (2*n) ≤ t/4

structure Parameters (d D : ℕ) (K L n : ℝ) : Prop where
  hd : 1 ≤ (d:ℝ)
  hD : 10^7 * (d:ℝ) ≤ D
  hL : 10000 * (d:ℝ) ≤ L
  hDL : (D:ℝ) ≤ L
  hK : 10^6 * L ≤ log K
  hk : 1 ≤ K
  hn : 1 ≤ n
  small : ((D:ℝ)+1) * log (2*n) ≤ L/8

namespace Parameters
variable {d D : ℕ} {K L n : ℝ}

theorem of_scale (hd : 1 ≤ d) (hD : D = 10^9 * d) (hL : L = 10^4 * (D:ℝ)^3)
    (hK : 10^15 * (D:ℝ)^3 ≤ log K) (hk : 1 ≤ K) (h1 : 1 ≤ n)
    (hn : n ≤ exp (110*(D:ℝ)^2)) : Parameters d D K L n := by
  have hd' : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr hd
  have hD' : (D:ℝ) = 10^9 * (d:ℝ) := by rw [hD]; push_cast; norm_num
  have hD1 : 1 ≤ (D:ℝ) := by linarith only [hd',hD']
  have hD2 : (D:ℝ) ≤ (D:ℝ)^2 := by nlinarith only [hD1]
  have hD3 : (D:ℝ)^2 ≤ (D:ℝ)^3 := by
    simpa [pow_succ] using mul_le_mul_of_nonneg_right hD2 (Nat.cast_nonneg D : (0:ℝ) ≤ D)
  refine ⟨hd',by linarith only [hd',hD'],by linarith only [hL,hD3,hD2,hD',hd'],
    by linarith only [hL,hD3,hD2,hD1],?_,hk,h1,?_⟩
  · rw [hL]
    linarith only [hK,show 0 ≤ (D:ℝ)^3 by positivity]
  have hn0 : 0 < n := zero_lt_one.trans_le h1
  have he : log (2*n) ≤ 111*(D:ℝ)^2 := by
    rw [log_mul (by norm_num) hn0.ne']
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      (log_le_iff_le_exp hn0).mpr hn,hD1,hD2]
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ (D:ℝ)+1 by positivity)
  linarith only [h,hD3,hL,hD1,hD2]

variable (h : Parameters d D K L n)
include h

lemma D1 : 1 ≤ (D:ℝ) := by linarith only [h.hd,h.hD]
lemma L1 : 10000 ≤ L := by linarith only [h.hd,h.hL]
lemma npos : 0 < n := zero_lt_one.trans_le h.hn
lemma Kpos : 0 < K := zero_lt_one.trans_le h.hk
lemma Lpos : 0 < L := by linarith only [h.L1]
lemma logn : log (2*n) ≤ L/8 := by
  have hn : 0 ≤ log (2*n) := log_nonneg (by linarith only [h.hn])
  linarith only [h.small,mul_nonneg (Nat.cast_nonneg D : (0:ℝ) ≤ D) hn]

lemma limits {x t : ℝ} (hx : 0 < x) (he : log (2*x) ≤ 12*L)
    (ht : 0 < t) (ht' : t ≤ 5*L) (hc : 1000 * (d:ℝ) * log (2*x) ≤ t/4) :
    Limits d K L x t := by
  have hd : 0 < (d:ℝ) := zero_lt_one.trans_le h.hd
  have hkl : 10^6 * L ≤ log K := h.hK
  refine ⟨h.hk,?_,?_,?_,ht,by linarith only [ht',h.hK,ht],hc⟩
  · have hx' := (log_le_log hx (show x ≤ 2*x by linarith only [hx])).trans he
    rw [rpow_def_of_pos h.Kpos,← log_le_iff_le_exp (by positivity),
      log_mul (by positivity) hd.ne',log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10000),
      log_le_sub_one_of_pos hd,h.hL,h.L1,hx',hkl]
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm _ (2:ℝ),rpow_def_of_pos h.Kpos,
      ← exp_log (show 0 < 2*x by positivity),← exp_add]
    apply absorb_exp
    have he' := mul_le_mul_of_nonneg_left h.hd (log_nonneg h.hk)
    linarith only [he',he,hkl,h.L1]
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm _ (2:ℝ),rpow_def_of_pos h.Kpos]
    apply absorb_exp
    linarith only [hkl,h.L1]

lemma original : Limits d K L n (L/4) := by
  have h0 := h.Lpos
  refine h.limits h.npos (by linarith only [h.logn,h0]) (by positivity)
    (by linarith only [h0]) ?_
  have hl := mul_le_mul_of_nonneg_right h.hD
    (log_nonneg (show 1 ≤ 2*n by linarith only [h.hn]))
  linarith only [hl,h.small,h0,log_nonneg (show 1 ≤ 2*n by linarith only [h.hn])]

lemma expanded {m : ℝ} (hm : 0 < m) (hm' : (D:ℝ) * log m ≤ 11*L) :
    Limits d K L (m*n) (5*L) := by
  have h0 := h.Lpos
  have he : (D:ℝ) * log (2*(m*n)) ≤ 12*L := by
    rw [mul_left_comm,log_mul hm.ne' (by have := h.npos; positivity)]
    linarith only [h.small,hm',h0,log_nonneg (show 1 ≤ 2*n by linarith only [h.hn])]
  have hl : log (2*(m*n)) ≤ 12*L := by
    by_cases hu : log (2*(m*n)) ≤ 0
    · linarith only [hu,h0]
    linarith only [mul_le_mul_of_nonneg_right h.D1 (le_of_not_ge hu),he]
  refine h.limits (mul_pos hm h.npos) hl (by positivity) le_rfl ?_
  by_cases hu : log (2*(m*n)) ≤ 0
  · linarith only [h0,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d : (0:ℝ) ≤ d) hu]
  linarith only [mul_le_mul_of_nonneg_right h.hD (le_of_not_ge hu),he,h0]

lemma count : n^(D+1) * exp (-L/2) ≤ exp (-L/3) := by
  have he := log_le_log h.npos (show n ≤ 2*n by linarith only [h.hn])
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ (D:ℝ)+1 by positivity)
  rw [← exp_log (pow_pos h.npos (D+1)),← exp_add,exp_le_exp,log_pow]
  push_cast
  linarith only [he',h.small,h.L1]

lemma guessed : exp (-L) ≤ exp (-L/2) / 2 * (3/4 * exp (-(L/4))) := by
  have he : 4 * exp (-L) ≤ exp (-L/2 + -(L/4)) :=
    absorb_exp (by linarith only [h.L1])
  rw [exp_add] at he
  linarith only [he,exp_pos (-L)]

lemma listed : exp (-2*L) ≤ exp (-L) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  exact absorb_exp (by linarith only [h.L1])

/-- At this scale log m is of order D². Only the combined positional
entropy D log m needs to exceed the cost of conditioning. -/
lemma rows : ∃ m : ℕ, 0 < (m:ℝ) ∧ 10*L ≤ (D:ℝ)*log (m:ℝ) ∧ (D:ℝ)*log (m:ℝ) ≤ 11*L := by
  have h1 : 0 < (D:ℝ) := zero_lt_one.trans_le h.D1
  let t := 10*L/(D:ℝ)
  let m := ⌈exp t⌉₊
  have hm : exp t ≤ (m:ℝ) := Nat.le_ceil _
  have hm0 := (exp_pos _).trans_le hm
  have he : (m:ℝ) < exp t+1 := Nat.ceil_lt_add_one (exp_pos _).le
  have he' : 2 * exp t ≤ exp (t+1) := absorb_exp (by linarith)
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (by norm_num) h.Lpos.le) h1.le
  have hhi : log (m:ℝ) ≤ t+1 := (log_le_iff_le_exp hm0).mpr
    (by linarith only [he,he',add_one_le_exp t,ht])
  have hlo : t ≤ log (m:ℝ) := (le_log_iff_exp_le hm0).mpr hm
  have hDt : (D:ℝ) * t = 10*L := mul_div_cancel₀ _ h1.ne'
  exact ⟨m,hm0,by linarith only [mul_le_mul_of_nonneg_left hlo h1.le,hDt],
    by linarith only [mul_le_mul_of_nonneg_left hhi h1.le,hDt,h.hDL]⟩

lemma impossible {m : ℝ} (hm : 0 < m)
    (hm₁ : 10*L ≤ (D:ℝ)*log m) (hm₂ : (D:ℝ)*log m ≤ 11*L) :
    exp (5*L) < m^(D+1) * (3/4 * exp (-2*L) - m^(D+1) * K ^ (-(1/50:ℝ))) := by
  have ht : 0 ≤ log m := nonneg_of_mul_nonneg_right
    (le_trans (by linarith only [h.Lpos]) hm₁) (zero_lt_one.trans_le h.D1)
  have hM := pow_pos hm (D+1)
  have hs : m^(D+1) * K ^ (-(1/50:ℝ)) ≤ exp (-2*L)/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_comm _ (4:ℝ),rpow_def_of_pos h.Kpos,
      ← exp_log hM,← exp_add]
    apply absorb_exp
    rw [log_pow]
    push_cast
    linarith only [hm₂,h.hK,h.L1,mul_le_mul_of_nonneg_right h.D1 ht]
  have hb : 2 * exp (5*L) < exp (log (m^(D+1)) + -2*L) := by
    apply absorb_exp_lt
    rw [log_pow]
    push_cast
    linarith only [hm₁,h.L1,ht]
  rw [exp_add,exp_log hM] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left hs hM.le]

end Parameters
end LogRank.Stretched.Parents
