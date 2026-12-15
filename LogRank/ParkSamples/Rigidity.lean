module
public import LogRank.ParkSamples.Iteration

/-! Sparse families in exponent two, with absolute constant 149. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Marton

variable {G : Type} [AddCommGroup G] [Fintype G]

namespace Family

variable (F : Family G)

variable {F} {d r : ℝ}

lemma half_log : 1/2 ≤ log 2 := by
  have h := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  norm_num at h
  linarith

lemma inv_cost (hd : 0 < d) : -d * log d ≤ 2*d*log 2 + 1/4 - d := by
  have h := log_le_sub_one_of_pos (show 0 < 1/(2^2*d) by positivity)
  rw [log_div one_ne_zero (by positivity),log_one,log_mul (by norm_num) hd.ne',
    log_pow] at h
  push_cast at h
  have hh := mul_le_mul_of_nonneg_left h hd.le
  rw [mul_sub d (1/_),show d*(1/(2^2*d)) = 1/4 by field_simp; ring] at hh
  linarith only [hh]

lemma price_bound (hd : 0 < d) (hr : 0 < r) {n : ℕ}
    (hn : n * d ≤ 74 * (1-d) + d) (hp : d^2 < 2^19*r*4^n) :
    d * log (1/r) ≤ 149 * log 2 := by
  have h := Real.log_le_log (by positivity) hp.le
  rw [log_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,
    show log 4 = 2*log 2 by rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num] at h
  push_cast at h
  rw [one_div,log_inv]
  have hh := (show (0:ℝ) < 1/2 by norm_num).trans_le half_log
  linarith only [inv_cost hd,mul_le_mul_of_nonneg_left h hd.le,half_log,hd,
    mul_le_mul_of_nonneg_left hn hh.le,mul_pos hd hh]

theorem ratio (hb : ∀ x : G, x+x=0) (hr : 0 < r) (hs : F.Sparse r)
    (hh : 0 < F.h) (hd : 0 < d) (he : d*F.h ≤ F.e) : d * log (1/r) ≤ 149 * log 2 := by
  have h₁ : d ≤ 1 := le_of_mul_le_mul_right (by rw [one_mul]; exact he.trans F.e_le) hh
  let a := 74 * (1-d) / d
  have ha : 0 ≤ a := div_nonneg (by linarith only [h₁]) hd.le
  apply price_bound (n := ⌊a⌋₊+1) hd hr
  · rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add_left ((le_div_iff₀ hd).mp (Nat.floor_le ha)) _
  by_contra! hp
  have h := duration hb hd hr.le _ hp hh he hs
  rw [Nat.cast_succ] at h
  exact (Nat.lt_floor_add_one a).not_ge ((le_div_iff₀ hd).mpr h)

/-- Average deficit for a family, normalized by the mean component entropy. -/
theorem rigidity (hb : ∀ x : G, x+x=0) (hr : 0 < r) (hs : F.Sparse r) :
    F.e * log (1/r) ≤ 149 * log 2 * F.h := by
  rcases F.e_nn.eq_or_lt with hz|hp
  · rw [← hz,zero_mul]
    exact mul_nonneg (by positivity) F.h_nn
  have hh := hp.trans_le F.e_le
  have ht := ratio hb hr hs hh (div_pos hp hh) (div_mul_cancel₀ _ hh.ne').le
  rwa [div_mul_eq_mul_div,div_le_iff₀ hh] at ht

end Family

end LogRank.Park
