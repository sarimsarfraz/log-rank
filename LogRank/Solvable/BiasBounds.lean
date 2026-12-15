module
public import LogRank.Solvable.Bias
public import LogRank.Interaction.Solvable.Bounds

/-!
# Polynomial bounds for the index of a constant coset
-/

@[expose] public section
noncomputable section
namespace LogRank.Solvable
open GroupEntropy GroupEntropy.Table GroupBranch Interaction.Solvable Real
open scoped Classical

theorem biasCost_le (r : ℕ) : biasCost r ≤ 274 * (1 + log (r:ℝ))^4 := by
  have hp := GroupEntropy.half_le_log_two
  apply (div_le_iff₀ (show 0 < log 2 by linarith only [hp])).mpr
  linarith only [vectorCost_rank r, mul_le_mul_of_nonneg_left hp
    (show 0 ≤ (1 + log (r:ℝ))^4 by positivity)]

lemma log_rank_mono (r : ℕ) : log (r:ℝ) ≤ log ((r:ℝ) + 1) := by
  by_cases hr : r = 0
  · simp [hr]
  exact log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one)

lemma biasCost_poly (r : ℕ) : biasCost r ≤ 274 * (1 + log ((r:ℝ) + 1))^4 := by
  refine (biasCost_le r).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg zero_le_one (log_natCast_nonneg r))
      (add_le_add le_rfl (log_rank_mono r)) _) (by norm_num)

variable {G A : Type} [Group G] [Fintype G] [Fintype A] [Group.IsSolvable G]

theorem low_poly (P : Table G A) (f : G → Bool) {r : ℕ} {C : ℝ}
    (hr : (productMatrix f).rank ≤ r) (hl : P.magnitude (value f) ≤ C) :
    ConstantCoset f (274 * C * (1 + log ((r:ℝ) + 1))^5) := by
  have hc := (P.magnitude_one f).trans hl
  have hc' := zero_le_one.trans hc
  have hx : 0 ≤ log ((r:ℝ)+1) := log_nonneg (by simp)
  refine (low P f hr hl).mono ?_
  have ht : C * log ((r:ℝ)+1) + 1 ≤ C * (1 + log ((r:ℝ)+1)) := by linarith only [hc]
  exact (mul_le_mul (biasCost_poly r) ht (by positivity) (by positivity)).trans_eq (by ring)

end LogRank.Solvable
