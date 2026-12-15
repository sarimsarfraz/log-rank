module

public import LogRank.StretchedSpec
public import LogRank.CheapBranch

/-!
# From a cubic logarithmic threshold to exponent 3/4

Write u for the fourth root of log(2r). With d the integer part of
u / (28 · 10⁹), the choice log K = 56 · 10⁹ u³ simultaneously gives
K^d ≥ r and log K ≥ 10¹⁵ D³ for D = 10⁹ d, whenever d ≥ 1.
For smaller u even the full support has size at most K.
-/
@[expose] public section
noncomputable section
namespace LogRank
open Real
open scoped Classical

lemma stretchedCost_pos (r : ℕ) : 0 < stretchedCost r :=
  exp_pos _

lemma stretchedCost_mono {r s : ℕ} (h : r ≤ s) : stretchedCost r ≤ stretchedCost s := by
  unfold stretchedCost
  have hl (m : ℕ) : 0 ≤ log (2 * (m:ℝ)) := by
    rcases Nat.eq_zero_or_pos m with hm|hm
    · simp [hm]
    linarith only [log_size_lower hm]
  have he : log (2 * (r:ℝ)) ≤ log (2 * (s:ℝ)) := by
    rcases Nat.eq_zero_or_pos r with hr|hr
    · simpa [hr] using hl s
    exact log_le_log (by positivity) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num))
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (hl r) he (by norm_num)) (by positivity))

namespace Stretched.Sign

def root (r : ℕ) : ℝ := log (2 * (r:ℝ)) ^ (1/4:ℝ)

def level (r : ℕ) : ℝ := exp (56 * 10^9 * (root r)^3)

lemma root_pos {r : ℕ} (hr : 0 < r) : 0 < root r :=
  rpow_pos_of_pos (by linarith only [log_size_lower hr]) _

lemma fourth {r : ℕ} (hr : 0 < r) : (root r)^4 = log (2 * (r:ℝ)) := by
  rw [root,← rpow_mul_natCast (by linarith only [log_size_lower hr])]
  norm_num

lemma cube {r : ℕ} (hr : 0 < r) : (root r)^3 = log (2 * (r:ℝ)) ^ (3/4:ℝ) := by
  rw [root,← rpow_mul_natCast (by linarith only [log_size_lower hr])]
  norm_num

lemma cube_large {r : ℕ} (hr : 0 < r) : 1/2 ≤ (root r)^3 := by
  have hx := root_pos hr
  rcases le_total (root r) 1 with h|h
  · have h₄ := (log_size_lower hr).trans_eq (fourth hr).symm
    rw [show 4 = 3+1 by rfl,pow_succ] at h₄
    exact h₄.trans (mul_le_of_le_one_right (by positivity) h)
  exact le_trans (by norm_num : (1:ℝ)/2 ≤ 1) (one_le_pow₀ h)

lemma level_one {r : ℕ} (hr : 0 < r) : 1 ≤ level r := by
  have := root_pos hr
  exact one_le_exp (by positivity)

lemma parameters {r : ℕ} (hr : 0 < r) :
    (r:ℝ) ≤ level r ∨
    ∃ d D : ℕ, 1 ≤ d ∧ D = 10^9*d ∧
      10^15 * (D:ℝ)^3 ≤ log (level r) ∧ (r:ℝ) ≤ level r ^ d := by
  let u := root r
  have hu : 0 < u := root_pos hr
  have h₄ : (r:ℝ) ≤ exp (u^4) := by
    rw [show u^4 = log (2 * (r:ℝ)) from fourth hr,exp_log (by positivity)]
    linarith only [Nat.cast_nonneg r (α := ℝ)]
  by_cases ht : u ≤ 28 * 10^9
  · left
    refine h₄.trans (exp_le_exp.mpr ?_)
    change u^4 ≤ 56 * 10^9 * u^3
    linarith only [mul_le_mul_of_nonneg_right ht (pow_pos hu 3).le,pow_pos hu 3]
  right
  let d := ⌊u / (28 * 10^9)⌋₊
  let D := 10^9 * d
  have hd : 1 ≤ d := (Nat.one_le_floor_iff _).mpr (by linarith only [ht])
  have hd₁ : (d:ℝ) * (28 * 10^9) ≤ u :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hd₂ : u ≤ (d:ℝ) * (56 * 10^9) := by
    have h₁ : u / (28*10^9) < (d:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h₁,show (1:ℝ) ≤ d from Nat.one_le_cast.mpr hd]
  refine ⟨d,D,hd,rfl,?_,?_⟩
  · rw [level,log_exp]
    have hD : (D:ℝ) = 10^9 * (d:ℝ) := by unfold D; push_cast; norm_num
    rw [hD]
    change _ ≤ 56 * 10^9 * u^3
    linarith only [pow_le_pow_left₀ (by positivity) hd₁ 3,pow_pos hu 3]
  refine h₄.trans ?_
  rw [level,← exp_nat_mul,exp_le_exp]
  change u^4 ≤ (d:ℝ) * (56 * 10^9 * u^3)
  linarith only [mul_le_mul_of_nonneg_right hd₂ (pow_pos hu 3).le]

/-- The bit cost absorbs all three logarithmic factors. -/
lemma absorb {r : ℕ} (hr : 0 < r) :
    1760 * level r * log (2 * (r:ℝ)) ^ 3 ≤ stretchedCost r := by
  let v := (root r)^3
  have hv : 1/2 ≤ v := cube_large hr
  have hv₀ : 0 ≤ v := by linarith only [hv]
  have hp : v ≤ exp v := by linarith only [add_one_le_exp v]
  have h₁ : 1760 ≤ exp ((4 * 10^9-4)*v) := by
    linarith only [hv,add_one_le_exp ((4 * 10^9-4)*v)]
  have h₂ : log (2 * (r:ℝ)) ^ 3 ≤ exp (4*v) := by
    rw [← fourth hr,show (root r ^ 4)^3 = v^4 by unfold v; ring]
    simpa only [← exp_nat_mul,Nat.cast_ofNat] using pow_le_pow_left₀ hv₀ hp 4
  refine le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ level r from (level_one hr).trans' zero_le_one))
    h₂ (pow_nonneg (by linarith only [log_size_lower hr]) 3) (by unfold level; positivity)) ?_
  rw [level,← exp_add,← exp_add,stretchedCost,← cube hr,exp_le_exp]
  unfold v
  linarith

end Stretched.Sign
end LogRank
