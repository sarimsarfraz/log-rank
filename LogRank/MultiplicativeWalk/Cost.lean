module

public import LogRank.MultiplicativeWalk.Log

/-!
# Cost estimates for the private path protocol
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

open Real

lemma half_log_two : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at h
  linarith

lemma log_rank {d : ℕ} (hd : 1 ≤ d) : (1:ℝ)/2 ≤ log (2*(d:ℝ)) := by
  have h : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  exact half_log_two.trans (log_le_log (by norm_num) (by linarith))

lemma log_labels (R : ℕ) : (1:ℝ)/2 ≤ log (2+(R:ℝ)) :=
  half_log_two.trans (log_le_log (by norm_num) (le_add_of_nonneg_right (Nat.cast_nonneg _)))

lemma label_bill (R : ℕ) :
    (2:ℝ) * Nat.clog 2 (R+1) + 1 ≤ 10 * log (2+(R:ℝ)) := by
  have hl := log_labels R
  by_cases he : R = 0
  · subst R
    norm_num
    norm_num at hl
    linarith
  have hp : 1 < R+1 := by omega
  let n := Nat.clog 2 (R+1)
  have hn : (n:ℝ) ≤ (n.pred:ℝ) + 1 := by exact_mod_cast (by rw [Nat.pred_eq_sub_one]; omega : n ≤ n.pred+1)
  have h₁ : (2:ℝ)^n.pred < 2+(R:ℝ) := by
    have ht : (2:ℝ)^n.pred < R+1 := by exact_mod_cast Nat.pow_pred_clog_lt_self 2 hp
    linarith
  have h₂ := log_le_log (by positivity) h₁.le
  rw [log_pow] at h₂
  change 2 * (n:ℝ) + 1 ≤ _
  linarith only [hl,hn,h₂,mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg n.pred)]

lemma bulk_bill {L H q n h t : ℝ}
    (hL : 1/2 ≤ L) (hH : 1/2 ≤ H) (hq : 1 ≤ q) (hh : 0 ≤ h)
    (hn : 0 ≤ n) (hn' : n ≤ 4*q*L + 1) (ht : t ≤ 10*H) :
    1 + (n+h)*t ≤ 4096*(h+1)*q*L^7*H := by
  have hqL : 1/2 ≤ q*L := by nlinarith
  have ha : (h+1)*q*L ≥ q*L := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  have hb : n+h ≤ 6*(h+1)*q*L := by
    linarith only [hn',ha,mul_le_mul_of_nonneg_left hqL (by linarith : 0 ≤ h+1)]
  have hc : (h+1)*q*L*H ≥ 1/4 := by nlinarith
  have h₇ : L ≤ 64 * L^7 := by
    have hp := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hL 6) (by linarith : 0 ≤ L)
    linarith
  calc
    _ ≤ 1 + (6*(h+1)*q*L) * (10*H) := by
      have h₁ := mul_le_mul_of_nonneg_left ht (show 0 ≤ n+h from add_nonneg hn hh)
      have h₂ := mul_le_mul_of_nonneg_right hb (show 0 ≤ 10*H by linarith)
      linarith
    _ ≤ 64*(h+1)*q*L*H := by linarith
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_right h₇
        (show 0 ≤ 64*(h+1)*q*H by
          have : 0 ≤ H := by linarith
          positivity)
      linarith

lemma bill_bound {d : ℕ} (hd : 1 ≤ d) (R h : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    (bill d R h (1/(4*q)):ℝ) ≤
      4096*(h+1:ℝ)*q*log (2*(d:ℝ))^7*log (2+(R:ℝ)) := by
  unfold bill
  push_cast
  refine bulk_bill (log_rank hd) (log_labels R) hq (Nat.cast_nonneg h)
    (Nat.cast_nonneg _) ?_ (label_bill R)
  have hL : 0 ≤ log (2*(d:ℝ)) := by linarith only [log_rank hd]
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans_eq ?_
  rw [one_div,div_inv_eq_mul]
  ring

lemma add_cost {d : ℕ} (hd : 1 ≤ d) (R h : ℕ) {q C : ℝ} (hq : 1 ≤ q) (hC : 1 ≤ C) :
    ((⌊C*q*log (2*(d:ℝ))^7⌋₊ + bill d R h (1/(4*q)) : ℕ) : ℝ) ≤
      (2*C+4096)*(h+1:ℝ)*q*log (2*(d:ℝ))^7*log (2+(R:ℝ)) := by
  have hL : 0 ≤ log (2*(d:ℝ)) := by linarith only [log_rank hd]
  have hH := log_labels R
  have h₁ : 1 ≤ 2*(h+1:ℝ)*log (2+(R:ℝ)) := by nlinarith [Nat.cast_nonneg (α := ℝ) h]
  have h₂ := Nat.floor_le (show 0 ≤ C*q*log (2*(d:ℝ))^7 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ C*q*log (2*(d:ℝ))^7 by positivity)
  rw [Nat.cast_add]
  linarith only [h₂,h₃,bill_bound hd R h hq]

#print axioms add_cost

end LogRank.MultiplicativeWalk
