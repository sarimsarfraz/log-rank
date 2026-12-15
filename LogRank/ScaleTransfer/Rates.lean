module

public import LogRank.ScaleTransfer.Independent

/-! Constants for separation of the two experiments. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


def spacing : ℕ := 10^65

def precision (A : ℝ) := exp (-(10^72*(A+1)))

def threshold (ℓ : ℕ) := exp (-1000 * ℓ)

def exponent (A : ℝ) (m : ℕ) := 4*(A+1)*m

def rarity (A R : ℝ) (m : ℕ) := 10^6*(A+R+1)*m

variable {ℓ m : ℕ} {A R r : ℝ}

lemma pow_exp_bound (hr : 0 ≤ r) (k : ℕ) : r^k ≤ exp (k*r) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ hr ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp r)) _

lemma precision_pos (A : ℝ) : 0 < precision A := exp_pos _

lemma precision_le (h : 0 ≤ A) : precision A ≤ 1 := exp_le_one_iff.mpr (by
  exact neg_nonpos.mpr (by positivity))

lemma threshold_pos (ℓ : ℕ) : 0 < threshold ℓ := exp_pos _

lemma threshold_small (h : 0 < ℓ) : 100^ℓ * threshold ℓ ≤ 1/16 := by
  rw [le_div_iff₀ (by norm_num),threshold]
  refine le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (pow_exp_bound (by norm_num : (0:ℝ) ≤ 100) _) (exp_pos _).le)
    (by linarith only [add_one_le_exp 16] : (16:ℝ) ≤ exp 16) (by norm_num)
    (mul_nonneg (exp_pos _).le (exp_pos _).le)) ?_
  rw [← exp_add,← exp_add,exp_le_one_iff]
  have he : 1 ≤ (ℓ:ℝ) := by exact_mod_cast h
  linarith only [he]

lemma good_rate (h : 0 < ℓ) (hA : 0 ≤ A) (hm : (m:ℝ) ≤ 2*spacing*ℓ) :
    32*(1024*precision A)^(2*ℓ) ≤ threshold ℓ ^ 2 * exp (-(exponent A m)) := by
  rw [precision,mul_pow,← exp_nat_mul]
  refine le_trans (mul_le_mul (by linarith only [add_one_le_exp 32] : (32:ℝ) ≤ exp 32)
    (mul_le_mul_of_nonneg_right (pow_exp_bound (by norm_num : (0:ℝ) ≤ 1024) _) (exp_pos _).le)
    (by positivity) (exp_pos _).le) ?_
  rw [← exp_add,← exp_add,threshold,← exp_nat_mul,← exp_add,exp_le_exp]
  have he : 1 ≤ (ℓ:ℝ) := by exact_mod_cast h
  have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ A+1 by positivity)
  unfold spacing at hh
  unfold exponent
  push_cast at *
  linarith only [he,hh,mul_nonneg hA (Nat.cast_nonneg (α := ℝ) ℓ)]

lemma bad_rate (h : 0 < ℓ) (hA : 0 ≤ A) (hr : 0 ≤ R) (hm : ℓ ≤ m) :
    32*R^(2*ℓ)*exp (-(rarity A R m)) ≤ threshold ℓ ^ 2 * exp (-(exponent A m)) := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith only [add_one_le_exp 32] : (32:ℝ) ≤ exp 32)
      (pow_exp_bound hr _) (by positivity) (exp_pos _).le) (exp_pos _).le) ?_
  rw [← exp_add,← exp_add,threshold,← exp_nat_mul,← exp_add,exp_le_exp]
  have he : 1 ≤ (ℓ:ℝ) := by exact_mod_cast h
  have hle : (ℓ:ℝ) ≤ m := by exact_mod_cast hm
  unfold exponent rarity
  push_cast
  linarith only [he,hle,mul_nonneg hA (Nat.cast_nonneg (α := ℝ) m),
    mul_nonneg hr (Nat.cast_nonneg (α := ℝ) ℓ),mul_le_mul_of_nonneg_left hle hr]

lemma independent_rate (h : 0 < ℓ) (hA : 0 ≤ A) (hr : 0 ≤ R) (hle : ℓ ≤ m)
    (hm : (m:ℝ) ≤ 2*spacing*ℓ) (hp : r ≤ exp (-(rarity A R m))) :
    16*(1024*precision A)^(2*ℓ) + 16*R^(2*ℓ)*r ≤
      threshold ℓ ^ 2 * exp (-(exponent A m)) := by
  have h1 := good_rate h hA hm
  have h2 := (mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ 32 * R^(2*ℓ))).trans (bad_rate h hA hr hle)
  linarith only [h1,h2]

lemma exponent_large (hm : 0 < m) (hA : 0 ≤ A) :
    A*m < exponent A m / 2 - log 2 := by
  have he : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  unfold exponent
  linarith only [he,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    mul_nonneg hA (Nat.cast_nonneg (α := ℝ) m)]

end LogRank.ScaleTransfer.Coord
