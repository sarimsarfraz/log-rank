module

public import LogRank.TangentAlgebra.Spec

/-!
# Absolute constants for the one-sided estimate
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {n : ℕ} {M : ℝ}

def base (n : ℕ) (M : ℝ) : ℝ := 2 ^ scale n M

lemma scale_lower (n : ℕ) (M : ℝ) : (n+1)^2 ≤ scale n M :=
  Nat.le_add_right _ _

lemma scale_degree (n : ℕ) (M : ℝ) : n+1 ≤ scale n M := by
  exact (show n+1 ≤ (n+1)^2 by nlinarith).trans (scale_lower n M)

lemma base_pow (n : ℕ) (M : ℝ) : (2:ℝ)^(n+1) ≤ base n M :=
  pow_le_pow_right₀ (by norm_num) (scale_degree _ _)

lemma base_two (n : ℕ) (M : ℝ) : 2 ≤ base n M := by
  exact (show (2:ℝ) ≤ 2^(n+1) by
    simpa using (pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) (Nat.succ_pos n))).trans
      (base_pow n M)

lemma base_one (n : ℕ) (M : ℝ) : 1 ≤ base n M :=
  one_le_pow₀ (by norm_num)

lemma base_factor (n : ℕ) (hM : 1 ≤ M) : M ≤ base n M := by
  have hp : 0 < M := zero_lt_one.trans_le hM
  apply (log_le_log_iff hp (zero_lt_one.trans_le (base_one n M))).mp
  rw [base,log_pow,← div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))

lemma base_degree (n : ℕ) (M : ℝ) : (n:ℝ) + 1 ≤ base n M := by
  apply le_trans _ (base_pow n M)
  exact_mod_cast (Nat.lt_two_pow_self (n := n+1)).le

lemma base_product (n : ℕ) (M : ℝ) : productBound n ≤ base n M ^ 2 := by
  rw [productBound,sq]
  exact mul_le_mul (base_degree _ _) ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_succ n)).trans (base_pow _ _)) (by positivity) (by unfold base; positivity)

lemma productBound_one (n : ℕ) : 1 ≤ productBound n :=
  one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num))

lemma polynomialGain_eq (n : ℕ) (M : ℝ) :
    polynomialGain n M = (base n M ^ (1000*(n+1)))⁻¹ := by
  rw [polynomialGain,base,← pow_mul,mul_comm]

lemma polynomialGain_pos (n : ℕ) (M : ℝ) : 0 < polynomialGain n M := by
  unfold polynomialGain
  positivity

lemma polynomialGain_le (n : ℕ) (M : ℝ) :
    polynomialGain n M ≤ (base n M ^ 10)⁻¹ := by
  rw [polynomialGain_eq]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by unfold base; positivity)
    (pow_le_pow_right₀ (base_one _ _) (by omega))

lemma polynomialGain_half (n : ℕ) (M : ℝ) : polynomialGain n M ≤ 1/2 := by
  refine (polynomialGain_le _ _).trans ?_
  rw [← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact (base_two _ _).trans (le_self_pow₀ (base_one _ _) (by decide))

lemma residualGain_pos (n : ℕ) (M : ℝ) : 0 < residualGain n M :=
  pow_pos (polynomialGain_pos _ _) _

lemma residualGain_half (n : ℕ) (M : ℝ) : residualGain n M ≤ 1/2 := by
  have hp := polynomialGain_half n M
  exact (pow_le_of_le_one (polynomialGain_pos _ _).le (by linarith : polynomialGain n M ≤ 1)
    (by decide : 10 ≠ 0)).trans hp

lemma residualGain_le_one (n : ℕ) (M : ℝ) : residualGain n M ≤ 1 :=
  (residualGain_half _ _).trans (by norm_num)

/-- A common bound absorbs both error terms in the centered estimate. -/
lemma residualGain_budget (n : ℕ) (hM : 1 ≤ M) :
    16 * productBound n * √M * residualGain n M ≤ polynomialGain n M := by
  have hb := base_one n M
  have hp := polynomialGain_half n M
  have hq := polynomialGain_pos n M
  have hs : √M ≤ base n M := (sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩ : √M ≤ M).trans
    (base_factor n hM)
  have h4 : 16 ≤ base n M ^ 4 := by
    rw [show (16:ℝ) = 2^4 by norm_num]
    exact pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (base_two n M) 4
  have hh : 16 * productBound n * √M ≤ base n M ^ 10 := by
    calc
      _ ≤ base n M ^ 4 * base n M ^ 2 * base n M :=
        mul_le_mul (mul_le_mul h4 (base_product _ _) (zero_le_one.trans (productBound_one _))
          (by positivity)) hs (sqrt_nonneg _) (by positivity)
      _ = base n M ^ 7 := by ring
      _ ≤ _ := pow_le_pow_right₀ hb (by norm_num)
  have he : base n M ^ 10 * polynomialGain n M ≤ 1 :=
    (mul_le_mul_of_nonneg_left (polynomialGain_le _ _) (by positivity)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  rw [residualGain,pow_succ,← mul_assoc]
  refine mul_le_of_le_one_left hq.le ?_
  exact (mul_le_mul hh (pow_le_of_le_one hq.le (by linarith) (by decide : 9 ≠ 0))
    (by positivity) (by positivity)).trans he

lemma scale_log (n : ℕ) (hM : 1 ≤ M) :
    (scale n M : ℝ) * log 2 ≤ 3*((n:ℝ)+1)^2*log (2*M*((n:ℝ)+1)) := by
  have hm := zero_lt_one.trans_le hM
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hl := log_nonneg hM
  have hc := (Nat.ceil_lt_add_one (div_nonneg hl h₂.le)).le
  have ht := mul_le_mul_of_nonneg_right hc h₂.le
  rw [add_mul,div_mul_cancel₀ _ h₂.ne',one_mul] at ht
  have h₁ : 1 ≤ ((n:ℝ)+1)^2 := one_le_pow₀ (by simp)
  have h₀ : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by simp)
  rw [TangentAlgebra.scale]
  push_cast
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) hm.ne']
  nlinarith only [ht,h₂,hl,mul_le_mul_of_nonneg_right h₁ h₂.le,
    mul_le_mul_of_nonneg_right h₁ hl,mul_nonneg (sq_nonneg ((n:ℝ)+1)) h₀]

theorem residualGain_cost (n : ℕ) (hM : 1 ≤ M) :
    log (2/residualGain n M) ≤ 50000*((n:ℝ)+1)^3*log (2*M*((n:ℝ)+1)) := by
  have hm := zero_lt_one.trans_le hM
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have h₁ : 1 ≤ ((n:ℝ)+1)^3 := one_le_pow₀ (by simp)
  have ht : log 2 ≤ log (2*M*((n:ℝ)+1)) :=
    log_le_log (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have ht' := h₂.le.trans ht
  have hu : log 2 ≤ ((n:ℝ)+1)^3 * log (2*M*((n:ℝ)+1)) :=
    ht.trans (le_mul_of_one_le_left ht' h₁)
  have hh := mul_le_mul_of_nonneg_left (scale_log n hM) (by positivity : 0 ≤ (n:ℝ)+1)
  rw [residualGain,polynomialGain,log_div (by norm_num) (by positivity),
    log_pow,log_inv,log_pow]
  push_cast
  linarith only [hu,hh,h₂]

end LogRank.TangentAlgebra

