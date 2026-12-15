module

public import LogRank.ScaleAlgebra.Loss

/-!
# Constants for the homogeneous symmetric square
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

/-- Fraction of the density budget reserved for any one test. -/
def portion (n : ℕ) : ℝ := (1 + (2:ℝ)^(2*n))⁻¹

def threshold (n s t : ℕ) : ℝ :=
  (portion n * blockWeight n s ^ 2 * blockWeight n t ^ 2)⁻¹

def gain (n s t : ℕ) : ℝ := blockWeight n s * blockWeight n t / amplification n

lemma portion_pos (n : ℕ) : 0 < portion n := by unfold portion; positivity

lemma threshold_pos (n s t : ℕ) : 0 < threshold n s t :=
  inv_pos.mpr (mul_pos (mul_pos (portion_pos n) (pow_pos (blockWeight_pos _ _) _))
    (pow_pos (blockWeight_pos _ _) _))

lemma gain_pos (n s t : ℕ) : 0 < gain n s t :=
  div_pos (mul_pos (blockWeight_pos _ _) (blockWeight_pos _ _)) (amplification_pos _)

lemma gain_threshold (n s t : ℕ) : gain n s t ^ 2 * (2 * threshold n s t) ≤ 1 := by
  have hs := blockWeight_pos n s
  have ht := blockWeight_pos n t
  have hp := portion_pos n
  have hf := amplification_pos n
  rw [gain,threshold]
  field_simp
  rw [portion,amplification]
  have hu : 1 ≤ (2:ℝ)^(2*n) := one_le_pow₀ (by norm_num)
  have h : 0 < 1 + (2:ℝ)^(2*n) := by positivity
  rw [← pow_mul,show (n+1)*2 = 2*n+2 by omega,pow_add]
  field_simp
  linarith

lemma threshold_bound (n s t : ℕ) :
    2 * threshold n s t ≤ (amplification n / (blockWeight n s * blockWeight n t))^2 := by
  have hg := gain_pos n s t
  rw [← inv_div,← gain,inv_pow,← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact gain_threshold n s t

private lemma penalty_cost {a b n : ℕ} (hn : a+b = n) (hn' : 0 < n) :
    ((2:ℝ)^(40*n^2))⁻¹ * (2^a * 2^b) ≤
      ((penalty n ^ (a-1) * penalty n ^ (b-1)) / amplification n)^2 *
        ((2:ℝ)^(2*n+1))⁻¹ := by
  rw [penalty,amplification,inv_pow,inv_pow,← mul_inv,div_eq_mul_inv,← mul_inv,
    inv_pow,← mul_inv,inv_mul_eq_div,div_le_iff₀ (by positivity),
    inv_mul_eq_div,le_div_iff₀ (by positivity)]
  simp only [← pow_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  have h1 : a-1 + (b-1) ≤ n := by omega
  have h2 := Nat.mul_le_mul_left (14*n) h1
  have h3 : n ≤ n^2 := by nlinarith
  nlinarith

lemma constant_bound {a b n : ℕ} (hn : a+b = n) (hn' : 0 < n) :
    ((2:ℝ)^(40*n^2))⁻¹ * (budget a * budget b) ≤
      gain n a b ^ 2 * ((2:ℝ)^(2*n+1))⁻¹ := by
  have ht := mul_le_mul_of_nonneg_right (penalty_cost hn hn')
    (sq_nonneg ((a.factorial:ℝ) * b.factorial))
  simpa only [gain,blockWeight,budget,div_pow,div_eq_mul_inv,mul_pow,mul_assoc,mul_comm,mul_left_comm]
    using ht

end LogRank.ScaleAlgebra
