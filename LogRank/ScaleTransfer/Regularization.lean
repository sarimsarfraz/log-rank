module

public import LogRank.ScaleTransfer.Stack

/-!
# Scalar regularization with a polynomial threshold in log dimension parameters
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X I : Type} [Fintype X] [Fintype I]
  {K a b d x r s : ℝ}

lemma log_le_twice_sqrt (h : 0 ≤ s) : log s ≤ 2 * √s := by
  have hs := log_le_rpow_div h (by norm_num : (0:ℝ)<1/2)
  rw [← Real.sqrt_eq_rpow] at hs
  linarith

lemma absorb_sqrt (hx : 2 ≤ x) (hr : 1 ≤ r * x)
    (hs : 0 ≤ s) (h : 3*x ≤ √s) :
    √s + log s ≤ r*s := by
  have hxp : 0 < x := by linarith
  have hrp : 0 ≤ r := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ r*x) hxp
  have he : 3 ≤ r * √s :=
    calc
      _ ≤ 3 * (r*x) := by linarith
      _ = r * (3*x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hrp
  have hv := mul_le_mul_of_nonneg_right he (sqrt_nonneg s)
  rw [mul_assoc,mul_self_sqrt hs] at hv
  linarith only [hv, log_le_twice_sqrt hs]

lemma regular_cost {H D : ℝ} (hK : 2 ≤ K) (hd : 1 ≤ d) (hab : a < b)
    (hH : 2 ≤ H) (hD : 0 < D) (hDim : D ≤ H*K^d)
    (hs : (2 + log H + log (2*d) + 1/(b-a))^12 ≤ log K) :
    16 * K^a * (4*H)^2 * log D ≤ K^b := by
  have hk : 0 < K := by linarith
  have hkp := rpow_pos_of_pos hk a
  have hp : 0 < H := by linarith
  have hdp : 0 < d := by linarith
  have hr : 0 < b-a := by linarith
  have hh := log_nonneg (show 1 ≤ H by linarith)
  have ht := log_nonneg (show 1 ≤ 2*d by linarith)
  have hu : 0 ≤ 1/(b-a) := by positivity
  let x := 2 + log H + log (2*d) + 1/(b-a)
  have hx : 2 ≤ x := by unfold x; linarith
  have hx' : 0 < x := by linarith
  have hxr : 1 ≤ (b-a)*x := by
    rw [mul_comm, ← div_le_iff₀ hr]
    unfold x
    linarith
  have hl : 0 ≤ log K := log_nonneg (by linarith)
  have hn : 32*x ≤ √(log K) := by
    have h₁ : (32:ℝ) ≤ x^5 := by
      exact (show (32:ℝ) = 2^5 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) hx 5)
    refine (mul_le_mul_of_nonneg_right h₁ hx'.le).trans ?_
    rw [← pow_succ, le_sqrt (by positivity) hl, ← pow_mul]
    exact hs
  have hlog : 1 ≤ log K := by
    have h₁ : 2 ≤ √(log K) := by linarith
    exact le_trans (by norm_num : (1:ℝ) ≤ 2^2) ((pow_le_pow_left₀
      (by norm_num) h₁ 2).trans_eq (sq_sqrt hl))
  have hu' : log D ≤ H*d*log K := by
    have h₁ := log_le_log hD hDim
    rw [log_mul hp.ne' (rpow_pos_of_pos hk d).ne', log_rpow hk] at h₁
    have h₂ := one_le_mul_of_one_le_of_one_le hd hlog
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ H-1)
    linarith [log_le_sub_one_of_pos hp]
  refine (mul_le_mul_of_nonneg_left hu' (by positivity)).trans ?_
  rw [← log_le_log_iff (by positivity) (by positivity)]
  have ht' := absorb_sqrt hx hxr hl (by linarith)
  have hc : log (16:ℝ) ≤ 16 := log_le_self (by norm_num)
  have hc' : log (4:ℝ) ≤ 4 := log_le_self (by norm_num)
  have hdd := log_le_log hdp (by linarith : d ≤ 2*d)
  have hA : 0 < log K := by linarith
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) hp.ne',
    log_mul (by positivity) hA.ne', log_mul hp.ne' hdp.ne', log_rpow hk, log_rpow hk]
  push_cast
  unfold x at hn
  linarith

theorem regularization : ∃ L : ℕ, Regularization L := by
  refine ⟨12, ?_⟩
  intro X I _ _ A _ K d a b hk hd _ hab _ hs hdim μ v hv
  have hK : 0 < K := by linarith
  have hK' : 1 ≤ K^d := one_le_rpow (by linarith) (by linarith)
  obtain ⟨ν,hν,h⟩ := regularize_exact μ v hv hK a
  refine ⟨ν,hν.mono ?_,h⟩
  apply regular_cost hk hd hab (by simp) _ _ hs
  · rw [Fintype.card_sum,Fintype.card_bool,Nat.cast_add]
    positivity
  rw [Fintype.card_sum,Fintype.card_bool,Fintype.card_sigma,Nat.cast_add,Nat.cast_sum]
  have hv' := sum_le_sum (s := univ) fun i _ => hdim i
  rw [sum_const,card_univ,nsmul_eq_mul] at hv'
  push_cast
  linarith

end LogRank.ScaleTransfer
