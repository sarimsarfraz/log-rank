module
public import LogRank.DyadicPrice.Alternative

/-! Choosing an even degree and extracting a linear block estimate. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Moments
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {r m b : ℕ} {z t L : ℝ}

lemma exp_one_le : exp 1 ≤ 4 := by
  rw [← le_log_iff_exp_le (by norm_num),show (4:ℝ) = 2^2 by norm_num,log_pow]
  push_cast
  linarith only [Park.Family.half_log]

lemma degree (hr : 2 ≤ r) :
    ∃ m : ℕ, 0 < m ∧ Even m ∧ 6*log (2*(r:ℝ)) ≤ m ∧ m ≤ 10*log (2*(r:ℝ)) := by
  have h := log_two_le r (by omega)
  have hp : 0 < 3*log (2*(r:ℝ)) := by linarith
  refine ⟨2 * ⌈3*log (2*(r:ℝ))⌉₊,Nat.mul_pos (by decide) (Nat.ceil_pos.mpr hp),
    even_two_mul _,?_⟩
  push_cast
  constructor
  · linarith only [Nat.le_ceil (3*log (2*(r:ℝ)))]
  · linarith only [Nat.ceil_lt_add_one hp.le,h]

lemma magnitude (hr : 2 ≤ r) (hm : 6*log (2*(r:ℝ)) ≤ m)
    (ht : 1/(2*(r:ℝ))^2/4 ≤ t) : 1/(4:ℝ)^m ≤ t^2 := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < 2*(r:ℝ) := by positivity
  have h₁ : (2*(r:ℝ))^6 ≤ (4:ℝ)^m := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    exact hm.trans (le_mul_of_one_le_right (by positivity)
      ((le_log_iff_exp_le (by norm_num)).mpr exp_one_le))
  have h₂ : 1/(2*(r:ℝ))^3 ≤ t := by
    refine le_trans ?_ ht
    field_simp
    linarith only [hr']
  refine (one_div_le_one_div_of_le (by positivity) h₁).trans ?_
  simpa only [div_pow,one_pow,← pow_mul] using pow_le_pow_left₀ (by positivity) h₂ 2

lemma block_size (hm : 0 < m) (hz : 0 < z) (hl : 1/(4:ℝ)^m ≤ t^2)
    (hu : (b:ℝ)^m * t^2 ≤ z^m * exp 1) : (b:ℝ) ≤ 16*z := by
  have h : ((b:ℝ)/4)^m ≤ (z*4)^m := by
    rw [div_pow,mul_pow,← mul_one_div]
    exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (b:ℝ)^m)).trans
      (hu.trans (mul_le_mul_of_nonneg_left
        (exp_one_le.trans (le_self_pow₀ (by norm_num) hm.ne')) (by positivity)))
  linarith only [le_of_pow_le_pow_left₀ hm.ne' (by positivity) h]

lemma budget_of_blocks (hL : 0 < L) (hm : 0 < m) (hz : 1 ≤ z)
    (hu : m ≤ 10*log (2*(r:ℝ)))
    (hb : ∀ b : ℕ, 0 < b → ((m*b:ℕ):ℝ) ≤ L → (b:ℝ) ≤ 16*z) :
    1/z ≤ 170*log (2*(r:ℝ))/L := by
  let n := ⌊L/m⌋₊
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < z := by linarith
  have hn : (n:ℝ) ≤ 16*z := by
    rcases n.eq_zero_or_pos with h|h
    · rw [h,Nat.cast_zero]; positivity
    refine hb n h ?_
    rw [Nat.cast_mul,mul_comm]
    exact (le_div_iff₀ hm').mp (Nat.floor_le (by positivity))
  have htt : L < ((n:ℝ)+1)*m := (div_lt_iff₀ hm').mp (Nat.lt_floor_add_one _)
  have hh := mul_le_mul (show (n:ℝ)+1 ≤ 17*z by linarith only [hn,hz]) hu hm'.le (by positivity)
  rw [div_le_div_iff₀ hp hL]
  linarith only [htt,hh]

end LogRank.Dyadic.Moments
