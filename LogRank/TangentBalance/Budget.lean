module

public import LogRank.TangentBalance.Spec

/-!
# Polynomial size thresholds for matching and the union estimate
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBalance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra ScaleTransfer TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {D N : ℕ} {K R : ℝ}

lemma size_budget (hd : 2 ≤ D) (hn : 6 ≤ N) (ht : (2+(D:ℝ))^N ≤ log K) :
    4096 ≤ log K ∧ 64*D ≤ log K := by
  have hd' : (2:ℝ) ≤ D := by exact_mod_cast hd
  have hN := (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 2+D) hn).trans ht
  have h₁ : 4 ≤ 2+(D:ℝ) := by linarith
  constructor
  · exact (show (4096:ℝ) = 4^6 by norm_num).trans_le
      ((pow_le_pow_left₀ (by norm_num) h₁ 6).trans hN)
  rw [pow_succ] at hN
  have hh : 64 ≤ (2+(D:ℝ))^5 :=
    le_trans (by norm_num : (64:ℝ) ≤ 4^5) (pow_le_pow_left₀ (by norm_num) h₁ _)
  exact (mul_le_mul hh (by linarith : (D:ℝ) ≤ 2+D) (by positivity) (by positivity)).trans hN

lemma quarter_large (hk : 2 ≤ K) (h : 4096 ≤ log K) : 288 ≤ K^(1/4:ℝ) := by
  rw [rpow_def_of_pos (by linarith : 0 < K)]
  exact le_trans (by linarith) (add_one_le_exp _)

lemma eighth_large (hk : 2 ≤ K) (h : 4096 ≤ log K) :
    128 / K^(1/4:ℝ) ≤ (K^(-(1/16:ℝ)))^2 := by
  have hp : 0 < K := by linarith
  rw [div_le_iff₀ (by positivity),← rpow_mul_natCast hp.le,← rpow_add hp,
    rpow_def_of_pos hp]
  push_cast
  exact le_trans (by linarith) (add_one_le_exp _)

lemma dimension_budget (hk : 2 ≤ K) (h : 64*D ≤ log K) :
    1 + D*log K ≤ K^(1/4:ℝ) := by
  have hp : 0 < K := by linarith
  have h₀ := log_nonneg (by linarith : 1 ≤ K)
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ log K * (1/8) + 1)
    (add_one_le_exp _) 2
  rw [sq (exp _),← exp_add,show log K * (1/8) + log K * (1/8) = log K * (1/4) by ring,
    ← rpow_def_of_pos hp] at he
  nlinarith only [h₀,he,mul_le_mul_of_nonneg_right h h₀]

lemma union_budget (hk : 2 ≤ K) (h : 64*D ≤ log K) (hr : R ≤ K^D) :
    R * exp (-(K^(1/4:ℝ))) ≤ 1/2 := by
  refine (mul_le_mul_of_nonneg_right hr (exp_pos _).le).trans ?_
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num),one_mul,
    ← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by norm_num),log_pow]
  linarith only [dimension_budget hk h,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end LogRank.TangentBalance
