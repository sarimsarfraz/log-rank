module
public import LogRank.Fractional.Sparse.Scales

/-!
# Logarithmic cost of one stage
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Sparse
open Real Bounds Margin

variable {r s : ℕ} {δ α : ℝ} (hr : 1 ≤ r) (ha : 0 < α) (ha' : α ≤ 1)
include hr ha ha'

lemma matching_bits (hs : 1 ≤ s) :
    (Matching.stepCost s (r+2*rankCap r α):ℝ) ≤ 2 * log (s:ℝ) + 120 * core r α := by
  have hk := rankCap_pos r α
  have hr' := Nat.one_le_cast (α := ℝ) |>.mpr hr
  have hs' := Nat.one_le_cast (α := ℝ) |>.mpr hs
  have hk' : 1 ≤ 2*(rankCap r α:ℝ) :=
    by linarith only [Nat.one_le_cast (α := ℝ) |>.mpr hk]
  have hb : (r:ℝ) + 2*rankCap r α ≤ 2 * (r:ℝ) * (2*rankCap r α) := by
    have hx := le_mul_of_one_le_right (Nat.cast_nonneg r) hk'
    have hy := le_mul_of_one_le_left (by positivity : 0 ≤ 2*(rankCap r α:ℝ)) hr'
    linarith only [hx,hy]
  have hc : 1 ≤ (s:ℝ) * ((r:ℝ) + 2*rankCap r α) :=
    one_le_mul_of_one_le_of_one_le hs' (by linarith only [hr',hk'])
  have he : (s:ℝ) * ((r:ℝ) + 2*rankCap r α) + 1 ≤
      2 * ((s:ℝ) * (2 * (r:ℝ) * (2*rankCap r α))) := by
    linarith only [hc,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg s)]
  have hl := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hl
  have ht := clog_le (Nat.succ_pos (s*(r+2*rankCap r α)))
  rw [Matching.stepCost,Nat.cast_add,Nat.cast_one]
  push_cast at ht
  obtain ⟨h₀,h₁,h₂,_⟩ := core_components hr ha ha'
  linarith only [ht,hl,h₀,h₁,h₂,rank_log hr ha ha']

lemma cut_bits (hs : 1 ≤ s) :
    2 * (Nat.clog 2 ⌈(s:ℝ)/tolerance r α⌉₊:ℝ) ≤
      4 * log (s:ℝ) + 500 * core r α := by
  have ht := tolerance_pos r ha
  have hl : tolerance r α ≤ 1 := (tolerance_le _ _).trans (by linarith only [ha'])
  have hs' := Nat.one_le_cast (α := ℝ) |>.mpr hs
  have he : 1 ≤ (s:ℝ) / tolerance r α := (one_le_div ht).mpr (hl.trans hs')
  have hh := log_ceil he
  have hu := clog_le (Nat.ceil_pos.mpr (zero_lt_one.trans_le he))
  have hd : log ((s:ℝ)/tolerance r α) = log s + log (tolerance r α)⁻¹ := by
    rw [div_eq_mul_inv,log_mul (by positivity) (by positivity)]
  rw [hd] at hh
  linarith only [hh,hu,log_tolerance hr ha ha',(core_components hr ha ha').2.1,
    (core_components hr ha ha').1]

lemma leaf_bits (hs : 1 ≤ s) :
    (leafCost r s α:ℝ) ≤ s * (6 * log (s:ℝ) + 620 * core r α) := by
  have hp := core_pos hr ha ha'
  have hl := log_natCast_nonneg s
  have hh := le_mul_of_one_le_left (by positivity : 0 ≤ 4 * log (s:ℝ) + 500 * core r α)
    (Nat.one_le_cast (α := ℝ) |>.mpr hs)
  unfold leafCost
  push_cast
  linarith only [cut_bits hr ha ha' hs,
    mul_le_mul_of_nonneg_left (matching_bits hr ha ha' hs) (Nat.cast_nonneg s),hh]

lemma margin_bits (hd : 0 < δ) (hu : δ ≤ 1) :
    (rounds δ:ℝ) * (2 * (Nat.clog 2 (splitCap r δ α):ℝ)) ≤
      10^9 * (δ⁻¹)^6 * core r α := by
  have ht := clog_le (splitCap_pos r δ ha)
  have hlog := log_split hr ha ha' hd hu
  have hc := core_pos hr ha ha'
  have hh := (core_components hr ha ha').1.trans
    (le_mul_of_one_le_left hc.le (one_le_pow₀ (n := 4) ((one_le_inv₀ hd).mpr hu)))
  have hv : 2 * (Nat.clog 2 (splitCap r δ α):ℝ) ≤ 5*10^6 * (δ⁻¹)^4 * core r α := by
    linarith only [ht,hlog,hh]
  refine (mul_le_mul (rounds_le hd hu) hv (by positivity) (by positivity)).trans ?_
  linarith only [show 0 ≤ (δ⁻¹)^6 * core r α by positivity]

end LogRank.Fractional.Sparse
