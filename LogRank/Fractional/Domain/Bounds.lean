module
public import LogRank.Fractional.Domain.Dense

/-!
# Explicit costs of the rank completion and the subgroup splits
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Real Margin

def core (r : ℕ) (α : ℝ) := (α⁻¹)^2 * log (2 * (r:ℝ) / α)

namespace Bounds
variable {r : ℕ} {δ α : ℝ}

lemma log_ceil {x : ℝ} (h : 1 ≤ x) : log (⌈x⌉₊:ℝ) ≤ log 2 + log x := by
  have hp := zero_lt_one.trans_le h
  rw [← log_mul (by norm_num) hp.ne']
  apply log_le_log (hp.trans_le (Nat.le_ceil x))
  linarith only [h,Nat.ceil_lt_add_one hp.le]

lemma rounds_le (hd : 0 < δ) (hd' : δ ≤ 1) : (rounds δ:ℝ) ≤ 66*(δ⁻¹)^2 := by
  have hi := (one_le_inv₀ hd).mpr hd'
  have ht := Nat.ceil_lt_add_one (by positivity : 0 ≤ 64 / δ^2)
  rw [div_eq_mul_inv,← inv_pow] at ht
  rw [rounds,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,← inv_pow]
  linarith only [ht,one_le_pow₀ (n := 2) hi]

variable (hr : 1 ≤ r) (ha : 0 < α) (ha' : α ≤ 1)
include hr ha ha'

lemma core_components :
    1/2 ≤ core r α ∧ log 2 ≤ core r α ∧ log (r:ℝ) ≤ core r α ∧ log α⁻¹ ≤ core r α := by
  have hi := (one_le_inv₀ ha).mpr ha'
  have h := Size.log_components hr hi
  have hu : Size.L r α⁻¹ ≤ core r α := by
    rw [core,div_eq_mul_inv]
    exact (Size.weighted hr hi).2
  exact ⟨(Size.half hr hi).trans hu,h.1.trans hu,h.2.1.trans hu,h.2.2.trans hu⟩

lemma core_pos : 0 < core r α := by linarith only [(core_components hr ha ha').1]

lemma rank_log : log (2 * (rankCap r α:ℝ)) ≤ 50 * core r α := by
  have hc := core_pos hr ha ha'
  have ht : 1 ≤ exp (48 * (α⁻¹)^2 * log (2 * (r:ℝ) / α)) := by
    rw [Real.one_le_exp_iff, mul_assoc]
    exact mul_nonneg (by norm_num) hc.le
  have hk := rankCap_pos r α
  rw [log_mul (by norm_num) (by positivity)]
  unfold rankCap
  rw [mul_assoc]
  have hh := log_ceil ht
  rw [log_exp,mul_assoc] at hh
  change _ ≤ log 2 + 48 * core r α at hh
  linarith only [hh,(core_components hr ha ha').2.1]

lemma log_tolerance : log (tolerance r α)⁻¹ ≤ 110 * core r α := by
  obtain ⟨hc,h₂,_,hi⟩ := core_components hr ha ha'
  unfold tolerance
  rcases min_choice (α/4) (200 * ((rankCap r α:ℝ)+1)^2)⁻¹ with h|h
  · rw [h,log_inv,log_div ha.ne' (by norm_num),show (4:ℝ) = 2^2 by norm_num,log_pow]
    rw [log_inv] at hi
    norm_num
    linarith only [hc,h₂,hi]
  rw [h,inv_inv,log_mul (by norm_num) (by positivity),log_pow]
  have hk : 1 ≤ (rankCap r α:ℝ) := Nat.one_le_cast.mpr (rankCap_pos r α)
  have hl := (log_le_log (by positivity : 0 < (rankCap r α:ℝ) + 1)
    (by linarith only [hk] : (rankCap r α:ℝ)+1 ≤ 2*rankCap r α)).trans (rank_log hr ha ha')
  have h₂₀₀ := log_le_log (by norm_num : (0:ℝ) < 200) (by norm_num : (200:ℝ) ≤ 2^8)
  rw [log_pow] at h₂₀₀
  push_cast at *
  linarith only [hc,hl,h₂₀₀,h₂]

lemma log_split (hd : 0 < δ) (hd' : δ ≤ 1) :
    log (splitCap r δ α:ℝ) ≤ 10^6 * (δ⁻¹)^4 * core r α := by
  have ht := tolerance_pos r ha
  have ht' : tolerance r α ≤ 1 := (tolerance_le _ _).trans (by linarith only [ha'])
  have hu := (one_le_inv₀ ht).mpr ht'
  have h₁ : 1 ≤ indexBound δ (tolerance r α) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hu)
  refine (log_ceil h₁).trans ?_
  rw [indexBound,log_mul (by norm_num) (by positivity),log_pow,Nat.cast_pow]
  have hv := core_pos hr ha ha'
  have hi := (one_le_inv₀ hd).mpr hd'
  have h₂ := (core_components hr ha ha').2.1.trans
    (le_mul_of_one_le_left hv.le (one_le_pow₀ (n := 4) hi))
  have hh := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (rounds_le hd hd') 2)
    (log_tolerance hr ha ha') (log_nonneg hu) (sq_nonneg _)
  linarith only [hh,h₂,mul_nonneg (by positivity : 0 ≤ (δ⁻¹)^4) hv.le]

lemma dense_log : log (2 * (denseRank r α:ℝ)) ≤
    10^9 * (α⁻¹)^8 * log (2 * (r:ℝ) / α) := by
  have hk := rankCap_pos r α
  have hn := splitCap_pos r α ha
  have hi := (one_le_inv₀ ha).mpr ha'
  have hv := core_pos hr ha ha'
  have hh := mul_le_mul (rounds_le ha ha') (log_split hr ha ha' ha ha')
    (log_nonneg (Nat.one_le_cast.mpr hn)) (by positivity)
  have hle := le_mul_of_one_le_left hv.le (one_le_pow₀ (n := 6) hi)
  have hm := rank_log hr ha ha'
  rw [denseRank,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,Nat.cast_mul,Nat.cast_ofNat]
  have hc := (core_components hr ha ha').2.1
  unfold core at *
  linarith only [hh,hle,hm,hc,hv]

end Bounds
end LogRank.Fractional
