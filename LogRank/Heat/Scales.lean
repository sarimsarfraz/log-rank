module
public import LogRank.Heat.Average

/-! Numerical bounds for dyadic grids at the prescribed powers of K. -/

@[expose] public section
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Real Finset
open scoped Classical

/-- All times lie within a factor two of the prescribed window. -/
structure Grid.Good (T : Grid) (K : ℝ) : Prop where
  one : 1 ≤ K
  large : 30 ≤ log K
  start : K ^ (1/5:ℝ) ≤ 2 * T.A
  stop : (2:ℝ)^T.L * T.A ≤ K ^ (2/5:ℝ)
  scales : log K ≤ 6 * T.L * log 2

lemma good_grid {K : ℝ} (hK : 1 ≤ K) (hl : 30 ≤ log K) : ∃ T : Grid, T.Good K := by
  obtain ⟨L,h₁,h₂⟩ := exists_nat_pow_near
    (one_le_rpow hK (by norm_num : (0:ℝ) ≤ 1/5)) (by norm_num : (1:ℝ) < 2)
  have hp := zero_lt_one.trans_le hK
  have hh := log_lt_log (rpow_pos_of_pos hp (1/5)) h₂
  rw [log_rpow hp,log_pow,Nat.cast_succ] at hh
  have hs : log K ≤ 6 * L * log 2 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hL : 0 < L := by
    by_contra! h
    rw [show L = 0 by omega,Nat.cast_zero] at hs
    linarith
  refine ⟨⟨2^L,L,by positivity,hL⟩,hK,hl,?_,?_,hs⟩
  · simp only [Nat.cast_pow,Nat.cast_ofNat]
    rw [pow_succ'] at h₂
    exact h₂.le
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  rw [show (2/5:ℝ) = 1/5 + 1/5 by norm_num,rpow_add hp]
  exact mul_self_le_mul_self (by positivity) h₁

namespace Grid.Good
variable {T : Grid} {K : ℝ} (h : T.Good K)

include h

theorem time_upper (u : T.Index) : (T.time u:ℝ) ≤ K ^ (2/5:ℝ) := by
  refine le_trans ?_ h.stop
  exact_mod_cast (T.time_lt u).le

theorem time_lower (u : T.Index) : K ^ (1/5:ℝ) / 2 ≤ (T.time u:ℝ) := by
  rw [div_le_iff₀' (by norm_num : (0:ℝ) < 2)]
  exact h.start.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (T.time_ge u)) zero_le_two)

theorem scales_lower : log K ≤ 6 * T.L := by
  have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  exact h.scales.trans (mul_le_of_le_one_right (by positivity) (by linarith))

theorem cost {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m:ℝ) / T.L ≤ 6 * log (2 * (m:ℝ)) / log K := by
  have he : 2 ^ Nat.clog 2 m ≤ 2 * m := by
    by_cases hp : 1 < m
    · have hd := Nat.pow_pred_clog_lt_self 2 hp
      rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos (b := 2) (by decide) hp),pow_succ']
      omega
    rw [show m = 1 by omega]
    simp
  have hb := log_le_log (by positivity : (0:ℝ) < 2^Nat.clog 2 m)
    (show (2:ℝ)^Nat.clog 2 m ≤ 2 * m by exact_mod_cast he)
  rw [log_pow] at hb
  have hL : (0:ℝ) < T.L := Nat.cast_pos.mpr T.hL
  have hl : 0 < log K := lt_of_lt_of_le (by norm_num) h.large
  rw [div_le_div_iff₀ hL hl]
  linarith [mul_le_mul_of_nonneg_left h.scales (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 m)),
    mul_le_mul_of_nonneg_right hb hL.le]

theorem density {d b : ℝ} (hb : 0 ≤ b) (hd : d ≤ b * log K) :
    d / (T.L * (T.A:ℝ)) ≤ 12 * b / K ^ (1/5:ℝ) := by
  have hp := zero_lt_one.trans_le h.one
  rw [div_le_div_iff₀ T.size_pos (by positivity)]
  calc
    _ ≤ b * log K * (2 * T.A) := by
      refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ K ^ (1/5:ℝ))).trans ?_
      exact mul_le_mul_of_nonneg_left h.start (mul_nonneg hb (log_nonneg h.one))
    _ ≤ b * (6 * T.L) * (2 * T.A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.scales_lower hb) (by positivity)
    _ = _ := by ring

theorem err_le {d b : ℝ} (hb : 0 ≤ b) (hd : d ≤ b * log K) :
    T.err d ≤ 16 * (2 * √(12 * b / K ^ (1/5:ℝ)) + 12 * b / K ^ (1/5:ℝ)) := by
  have he := h.density hb hd
  unfold Grid.err
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (sqrt_le_sqrt he) zero_le_two) he) (by norm_num)

theorem err_small {d b : ℝ} (hb : 0 ≤ b) (hd : d ≤ b * log K)
    (hs : 12 * b ≤ K ^ (1/5:ℝ)) : T.err d ≤ 192 * √b / K ^ (1/10:ℝ) := by
  have hp := zero_lt_one.trans_le h.one
  let v := 12 * b / K ^ (1/5:ℝ)
  have hv : 0 ≤ v := by unfold v; positivity
  have hv' : v ≤ 1 := (div_le_one (by positivity)).mpr hs
  have hle := le_sqrt_of_sq_le (show v^2 ≤ v by nlinarith)
  calc
    _ ≤ 16 * (2 * √v + v) := h.err_le hb hd
    _ ≤ 48 * √v := by linarith
    _ ≤ _ := by
      unfold v
      rw [sqrt_div (by positivity),sqrt_mul (by norm_num),sqrt_eq_rpow (K ^ (1/5:ℝ)),
        ← rpow_mul hp.le,show (1/5:ℝ)*(1/2) = 1/10 by norm_num,← mul_div_assoc]
      have hl : √(12:ℝ) ≤ 4 := by rw [sqrt_le_left (by norm_num)]; norm_num
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [mul_le_mul_of_nonneg_right hl (sqrt_nonneg b)]

end Grid.Good
end LogRank.Heat
