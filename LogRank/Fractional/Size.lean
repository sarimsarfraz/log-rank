module
public import LogRank.Fractional.Experiment

/-!
# Sizes of the two samples

Here u = 1/δ and L = log(2ru). Use t = ceil(32u²L) initial
rectangles. The auxiliary tests have length at most ceil(12uL).
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Size
open Real

def L (r : ℕ) (u : ℝ) := log (2 * (r:ℝ) * u)
def draws (r : ℕ) (u : ℝ) := ⌈32 * u^2 * L r u⌉₊
def limit (r : ℕ) (u : ℝ) := ⌈u * (12 * L r u)⌉₊
def threshold (r : ℕ) (u : ℝ) := exp (-u * (12 * L r u + 1)) / 2

variable {r : ℕ} {u : ℝ} (hr : 1 ≤ r) (hu : 1 ≤ u)
include hr hu

lemma log_components : log 2 ≤ L r u ∧ log (r:ℝ) ≤ L r u ∧ log u ≤ L r u := by
  have hr' : 1 ≤ (r:ℝ) := Nat.one_le_cast.mpr hr
  have hp := zero_lt_one.trans_le hr'
  have hq := zero_lt_one.trans_le hu
  have he : 2 * (r:ℝ) ≤ 2 * r * u := le_mul_of_one_le_right (by positivity) hu
  have hf : u ≤ 2 * r * u := le_mul_of_one_le_left hq.le (by linarith only [hr'])
  exact ⟨log_le_log (by norm_num) (by linarith only [hr',he]),
    log_le_log hp (by linarith only [hr',he]), log_le_log hq hf⟩

lemma half : 1/2 ≤ L r u := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith only [h,(log_components hr hu).1]

lemma pos : 0 < L r u := by linarith only [half hr hu]

lemma weighted : L r u ≤ u * L r u ∧ L r u ≤ u^2 * L r u :=
  ⟨le_mul_of_one_le_left (pos hr hu).le hu, le_mul_of_one_le_left (pos hr hu).le (one_le_pow₀ hu)⟩

lemma draws_one : 1 ≤ (draws r u:ℝ) := by
  refine le_trans ?_ (Nat.le_ceil _)
  linarith only [half hr hu,(weighted hr hu).2]

lemma draws_le : (draws r u:ℝ) + 2 ≤ 38 * u^2 * L r u := by
  have hl := pos hr hu
  have ht : (draws r u:ℝ) < 32 * u^2 * L r u + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [ht,half hr hu,(weighted hr hu).2]

lemma log_draws : log (draws r u:ℝ) ≤ 9 * L r u := by
  have hl := pos hr hu
  have hu' := zero_lt_one.trans_le hu
  have h : (draws r u:ℝ) ≤ 2^6 * u^2 * L r u := by
    linarith only [draws_le hr hu,(weighted hr hu).2,hl]
  refine (log_le_log (zero_lt_one.trans_le (draws_one hr hu)) h).trans ?_
  rw [log_mul (by positivity) hl.ne', log_mul (by positivity) (by positivity), log_pow, log_pow]
  push_cast
  linarith only [(log_components hr hu).1,(log_components hr hu).2.2,log_le_sub_one_of_pos hl]

lemma limit_le : (limit r u:ℝ) + 1 ≤ exp (6 * L r u) := by
  have hl := pos hr hu
  have hu' := zero_lt_one.trans_le hu
  have h : (limit r u:ℝ) + 1 ≤ 2^4 * u * L r u := by
    have ht : (limit r u:ℝ) < u * (12 * L r u) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [ht,half hr hu,(weighted hr hu).1]
  refine h.trans ((log_le_iff_le_exp (by positivity)).mp ?_)
  rw [log_mul (by positivity) hl.ne',log_mul (by positivity) hu'.ne',log_pow]
  push_cast
  linarith only [(log_components hr hu).1,(log_components hr hu).2.2,log_le_sub_one_of_pos hl]

lemma basis_le : 2 * ((r:ℝ) * draws r u + 1) ≤ exp (12 * L r u) := by
  have hr' : 1 ≤ (r:ℝ) := Nat.one_le_cast.mpr hr
  have ht := draws_one hr hu
  have h : 2 * ((r:ℝ) * draws r u + 1) ≤ 2^2 * r * (draws r u:ℝ) := by
    linarith only [one_le_mul_of_one_le_of_one_le hr' ht]
  refine h.trans ((log_le_iff_le_exp (by positivity)).mp ?_)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
  push_cast
  linarith only [(log_components hr hu).1,(log_components hr hu).2.1,log_draws hr hu]

lemma log_rank_le {R : ℕ} (h : R ≤ 2 * (2^draws r u * (r*draws r u))) :
    log (2 + (R:ℝ)) ≤ 48 * u^2 * L r u := by
  have hr' : 1 ≤ (r:ℝ) := Nat.one_le_cast.mpr hr
  have ht := draws_one hr hu
  have hR : (R:ℝ) ≤ 2 * ((2:ℝ)^draws r u * ((r:ℝ)*draws r u)) := by exact_mod_cast h
  have h₁ : 1 ≤ (2:ℝ)^draws r u * ((r:ℝ)*draws r u) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_mul_of_one_le_of_one_le hr' ht)
  have h₂ : 2 + (R:ℝ) ≤ 2^(draws r u + 2) * (r:ℝ) * draws r u := by
    rw [pow_add]
    linarith only [hR,h₁]
  refine (log_le_log (by positivity) h₂).trans ?_
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
  push_cast
  have hlog : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hv := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (draws r u:ℝ) + 2 by positivity)
  linarith only [hv,draws_le hr hu,log_draws hr hu,(log_components hr hu).2.1,(weighted hr hu).2]

end LogRank.Fractional.Size
