module
public import LogRank.TwoThirds.Scale

/-!
# A constant coset and deterministic communication at exponent two thirds

The descent is uniform over all subgroups, and the inverse hypothesis
is the same on every branch. The tiny-rank case is included by the
direct Fourier weight bound in the parameter lemma.
-/
@[expose] public section
noncomputable section
namespace LogRank
open GroupEntropy GroupBranch Real
open scoped Classical

lemma twoThirdsCost_mono : Monotone twoThirdsCost := by
  intro r s h
  unfold twoThirdsCost
  have hl (m : ℕ) : 0 ≤ log (2 * (m:ℝ)) := by
    rcases Nat.eq_zero_or_pos m with hm|hm
    · simp [hm]
    linarith only [TwoThirds.half_le_log hm]
  have he : log (2 * (r:ℝ)) ≤ log (2 * (s:ℝ)) := by
    rcases Nat.eq_zero_or_pos r with hr|hr
    · simpa [hr] using hl s
    exact log_le_log (by positivity) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num))
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (hl r) he (by norm_num)) (by positivity))

namespace TwoThirds
variable {G : Type} [Group G] [Fintype G] [Group.IsSolvable G]

theorem coset_of_rank (hi : Inverse) (f : G → Bool) {r : ℕ} (hr : (productMatrix f).rank ≤ r) :
    ConstantCoset f (twoThirdsCost r) := by
  have hp := (Products.rank_pos f).trans_le hr
  exact (Solvable.High.descent (one_le_pow₀ (level_one hp))
    (threshold hi hp) (unitaryTable G) f hr).mono (coset_cost_le hp)

theorem protocol_of_rank (hi : Inverse) (f : G → Bool) {r : ℕ} (hr : (productMatrix f).rank ≤ r) :
    ∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧ (n:ℝ) ≤ twoThirdsCost r := by
  have hp := (Products.rank_pos f).trans_le hr
  obtain ⟨n,hn,hc⟩ := Solvable.High.protocol (one_le_pow₀ (level_one hp))
    (threshold hi hp) f hr
  exact ⟨n,hn,hc.trans (cost_le hp)⟩

theorem coset (hi : Inverse) (f : G → Bool) :
    ConstantCoset f (twoThirdsCost (productMatrix f).rank) :=
  coset_of_rank hi f le_rfl

theorem protocol (hi : Inverse) (f : G → Bool) :
    ∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧
      (n:ℝ) ≤ twoThirdsCost (productMatrix f).rank :=
  protocol_of_rank hi f le_rfl

theorem solvable (hi : Inverse) : SolvableTwoThirds := by
  intro G _ _ _ f
  exact protocol hi f

theorem nilpotent (hi : Inverse) : NilpotentTwoThirds := by
  intro G _ _ _ f
  exact protocol hi f

theorem solvable_coset (hi : Inverse) : SolvableCosetTwoThirds := by
  intro G _ _ _ f
  exact coset hi f

end TwoThirds
end LogRank
