module
public import LogRank.Fractional.Sparse.Bits

/-!
# Total overhead before one full-group protocol
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Sparse
open Real Bounds Margin

def overhead (r : ℕ) (δ : ℝ) := (coverCap δ+1) * levelCost r (coverCap δ) δ (coverage δ)

variable {r : ℕ} {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
include hd hu

lemma overhead_factor :
    10^12 * (coverCap δ:ℝ)^2 * (δ⁻¹)^6 * scale δ ≤ exp (10^6 * scale δ) := by
  have hc := coverCap_pos hd
  have hp := scale_pos hd hu
  refine (log_le_iff_le_exp (by positivity)).mp ?_
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  have h₁ := log_le_log (by norm_num : (0:ℝ)<10) (by norm_num : (10:ℝ) ≤ 2^4)
  rw [log_pow] at h₁
  push_cast at *
  obtain ⟨_,ht,hi⟩ := scale_components hd hu
  linarith only [cover_log hd hu,h₁,ht,hi,log_le_sub_one_of_pos hp,hp]

variable (hr : 1 ≤ r)
include hr

lemma level_le : (levelCost r (coverCap δ) δ (coverage δ):ℝ) ≤
    10^11 * (coverCap δ:ℝ) * (δ⁻¹)^6 * work r δ := by
  have hs := coverCap_pos hd
  have hs' := Nat.one_le_cast (α := ℝ) |>.mpr hs
  have ha := coverage_pos hd
  have ha' := (coverage_le hd hu).trans hu
  obtain ⟨hm,hw,hcore⟩ := work_parts hd hu hr
  have ht := cover_log hd hu
  have hw' : 0 ≤ work r δ := by linarith only [hw]
  have hi : 1 ≤ (δ⁻¹)^6 := one_le_pow₀ ((one_le_inv₀ hd).mpr hu)
  have hl : (leafCost r (coverCap δ) (coverage δ):ℝ) ≤
      300000 * (coverCap δ:ℝ) * ((δ⁻¹)^6 * work r δ) := by
    refine (leaf_bits hr ha ha' hs).trans ?_
    rw [mul_assoc,mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [ht,hcore,hm,le_mul_of_one_le_left hw' hi,hw']) (Nat.cast_nonneg _)
  have hm' := margin_bits hr ha ha' hd hu
  have hh := mul_le_mul_of_nonneg_left hcore (by positivity : 0 ≤ (δ⁻¹)^6)
  have hc := le_mul_of_one_le_left (by positivity : 0 ≤ (δ⁻¹)^6 * work r δ) hs'
  unfold levelCost
  push_cast
  linarith only [hl,hm',hh,hc,show 0 ≤ (δ⁻¹)^6 * work r δ by positivity]

theorem overhead_le :
    (overhead r δ:ℝ) ≤ exp (10^6 * scale δ) * log (2*(r:ℝ)) := by
  have hs := coverCap_pos hd
  have hs' := Nat.one_le_cast (α := ℝ) |>.mpr hs
  have hl : 0 ≤ log (2*(r:ℝ)) := log_nonneg
    (by linarith only [Nat.one_le_cast (α := ℝ) |>.mpr hr])
  have hm := scale_pos hd hu
  have h₁ : (coverCap δ:ℝ)+1 ≤ 2*coverCap δ := by linarith only [hs']
  unfold overhead
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul h₁ (level_le hd hu hr) (by positivity) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (overhead_factor hd hu) hl)
  unfold work
  linarith only [show 0 ≤ (coverCap δ:ℝ)^2 * (δ⁻¹)^6 * scale δ * log (2*r) by positivity]

lemma leaf_rank_log : log (2 * ((2*rankCap r (coverage δ) : ℕ):ℝ)) ≤
    500 * (δ⁻¹)^4 * log (2*(r:ℝ)/δ) := by
  have ha := coverage_pos hd
  have ha' := (coverage_le hd hu).trans hu
  have hk := rankCap_pos r (coverage δ)
  push_cast
  rw [log_mul (by norm_num) (by positivity)]
  linarith only [rank_log hr ha ha',(core_components hr ha ha').2.1,core_bound hd hr,
    core_pos hr ha ha']

end LogRank.Fractional.Sparse
