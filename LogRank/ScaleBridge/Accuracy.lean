module
public import LogRank.ScaleBridge.Conflict

/-! Quantitative control of the accuracy cost of the model. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBridge
open ScaleBalance ScaleNuclear ScaleTransfer ScaleAlgebra Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


variable {n : ℕ} {C z : ℝ}

def accuracy (n : ℕ) : ℝ := 2 + log (2 / error n ^ 2)

lemma log_two_le : log 2 ≤ 1 := by
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma log_four_ge : 1 ≤ log 4 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
  norm_num at *
  linarith

lemma accuracy_eq (n : ℕ) :
    accuracy n = 2 + (21 + 330 * (n:ℝ)^2) * log 2 := by
  unfold accuracy error
  rw [log_div (by norm_num) (by positivity),log_pow,log_div (by positivity) (by norm_num),
    log_inv,log_pow,show (1024:ℝ) = 2^10 by norm_num,log_pow]
  push_cast
  ring

lemma accuracy_ge (n : ℕ) : 2 ≤ accuracy n := by
  rw [accuracy_eq]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (log_nonneg (by norm_num)))

lemma log_accuracy (n : ℕ) : log (accuracy n) ≤ 12 * log (2+n:ℝ) := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have h : accuracy n ≤ (2:ℝ)^10 * (2+n:ℝ)^2 := by
    rw [accuracy_eq]
    nlinarith only [hn,sq_nonneg (n:ℝ),
      mul_le_mul_of_nonneg_left log_two_le (by positivity : (0:ℝ) ≤ 21+330*(n:ℝ)^2)]
  have hh := log_le_log (by linarith only [accuracy_ge n]) h
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hh
  push_cast at hh
  linarith only [hh,log_le_log (by norm_num : (0:ℝ) < 2) (le_add_of_nonneg_right hn)]

def required (C : ℝ) (n : ℕ) :=
  exp (C * (log (2+n:ℝ))^2) * accuracy n ^ C

lemma accuracy_le (hC : 1 ≤ C) (n : ℕ) : accuracy n ≤ required C n := by
  have h : 1 ≤ accuracy n := by linarith [accuracy_ge n]
  have hh := self_le_rpow_of_one_le h hC
  exact hh.trans (le_mul_of_one_le_left (by linarith) (one_le_exp_iff.mpr
    (mul_nonneg (by linarith) (sq_nonneg _))))

lemma required_le (hC : 1 ≤ C) (hn : 9 ≤ n) (hz : log (2+n:ℝ) ≤ z) :
    required C n ≤ exp (13*C*z^2) := by
  have hn' : 9 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₀ : 1 ≤ log (2+n:ℝ) := log_four_ge.trans (log_le_log (by norm_num) (by linarith))
  have h₁ : 0 ≤ C := by linarith
  have h₂ : log (2+n:ℝ)^2 + log (accuracy n) ≤ 13*z^2 := by
    nlinarith only [h₀,log_accuracy n,hz,sq_nonneg (z-log (2+n:ℝ))]
  rw [required,rpow_def_of_pos (by linarith only [accuracy_ge n]),← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h₂ h₁]

end LogRank.ScaleBridge
