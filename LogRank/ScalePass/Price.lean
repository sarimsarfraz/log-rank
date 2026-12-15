module
public import LogRank.ScalePass.Recursion

/-! Cost of logarithmically many passes at polynomial dimension. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePass
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {s : Stage} {A U W δ a b x y u v : ℝ} {n m i j k p q : ℕ}

lemma iterations (hn : 9 ≤ n) :
    ∃ i : ℕ, n ≤ 2^i+2 ∧ (steps i:ℝ) ≤ 1800*log (2+n:ℝ) := by
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near (show 1 ≤ n by omega) (show 1 < (2:ℕ) by decide)
  refine ⟨i+1,by omega,?_⟩
  have hb : (1:ℝ)/2 ≤ log 2 := by
    have hh := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at hh
    linarith only [hh]
  have ht : (2:ℝ)^i ≤ n := by exact_mod_cast hi
  have hr := log_le_log (by positivity : (0:ℝ) < 2^i)
    (show (2:ℝ)^i ≤ 2+n by linarith only [ht])
  rw [log_pow] at hr
  have hs := log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ 2+n from le_add_of_nonneg_right (by positivity))
  unfold steps
  push_cast
  linarith only [hb,hs,hr,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) i)]

def price (d t : ℕ) : ℝ := 1800*d*t

lemma price_le (hd : 1 ≤ i) : (j:ℝ) ≤ price i j := by
  unfold price
  exact le_mul_of_one_le_left (by positivity)
    (by linarith only [show (1:ℝ) ≤ i by exact_mod_cast hd])

lemma allowance (hu : 1 ≤ U) (hd : 1 ≤ i) (j : ℕ)
    (hk : (steps k:ℝ) ≤ 1800*log (2+n:ℝ)) :
    level ((2+n:ℝ)^i) U (steps k) ^ j ≤
      exp (price i j * log (2+n:ℝ)^2) * U^(price i j) := by
  have hl : 0 ≤ log (2+n:ℝ) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [level,mul_pow]
  have ht : U^j ≤ U^(price i j) := by
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hu (price_le hd)
  refine mul_le_mul ?_ ht (by positivity) (exp_pos _).le
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_pow,log_pow,log_exp,price]
  have hv := mul_le_mul_of_nonneg_right hk
    (by positivity : 0 ≤ (j:ℝ)*i*log (2+n:ℝ))
  linarith only [hv]

lemma input (hd : 0 < δ) (hd' : δ < 1) :
    1 ≤ 2+log (2/δ) ∧ Major 2 (2+log (2/δ)) ∧ Major δ⁻¹ (2+log (2/δ)) := by
  have he := log_nonneg ((one_le_div hd).mpr (show δ ≤ 2 by linarith))
  have hu : 1 ≤ 2+log (2/δ) := by linarith only [he]
  refine ⟨hu,Major.two.mono hu,Major.of_neg_log hd ?_⟩
  rw [log_div (by norm_num) hd.ne']
  linarith only [log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]

end LogRank.ScalePass
