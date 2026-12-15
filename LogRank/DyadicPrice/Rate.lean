module
public import LogRank.DyadicRestrict.Main
public import LogRank.DyadicSquare.Main

/-! Explicit number of walks and a uniform budget for all sums of supported pairs. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park

variable {G : Type} [AddCommGroup G] [Fintype G]

def scales (L : ℝ) := ⌊log L / log 2⌋₊ + 1

def budget (r : ℕ) (L : ℝ) := exp (1 + 336*log (2*(r:ℝ))/log L)

lemma scales_pos (L : ℝ) : 1 ≤ scales L := Nat.succ_pos _

lemma budget_pos (r : ℕ) (L : ℝ) : 0 < budget r L := exp_pos _

variable {L : ℝ} {r : ℕ}

lemma top_le (hL : 1 ≤ L) : (topTime (scales L) : ℝ) ≤ L := by
  have hp : 0 < L := by linarith
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h := (le_div_iff₀ h₂).mp (Nat.floor_le (div_nonneg (log_nonneg hL) h₂.le))
  simp only [topTime,scales,Nat.add_sub_cancel,Nat.cast_pow,Nat.cast_ofNat]
  exact (log_le_log_iff (by positivity) hp).mp (by rwa [log_pow])

lemma scales_log (L : ℝ) : log L ≤ (scales L : ℝ) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have h : log L / log 2 < (scales L : ℝ) := by
    rw [scales,Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  have hh := (div_lt_iff₀ h₂).mp h
  exact hh.le.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h')

theorem budget_bound (hL : 1000 ≤ L) {a : ℝ} (ha : 0 ≤ a)
    (hu : a ≤ 168 * log (2 * (r:ℝ))) :
    exp (1 + 2*a/scales L) ≤ budget r L := by
  have hl : 1 < L := by linarith
  refine exp_le_exp.mpr (add_le_add le_rfl ?_)
  refine (div_le_div_of_nonneg_left (by positivity) (log_pos hl) (scales_log L)).trans ?_
  exact div_le_div_of_nonneg_right (by linarith only [hu]) (log_pos hl).le

end LogRank.Dyadic
