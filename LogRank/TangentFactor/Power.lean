module
public import LogRank.TangentFactor.Keep

/-!
# Absorbing the product estimate and the one-slot loss
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

variable {m u M : ℝ} {A j : ℕ}

def overlap (m : ℝ) (j A : ℕ) := 1/m^(j^A)
def width (u m : ℝ) (j A : ℕ) := u^(1/(j:ℝ)) * m^(j^A)

lemma jump (hj : 2 ≤ j) (A : ℕ) : 8*(j^A+1) ≤ j^(A+4) := by
  have h : 1 ≤ j^A := one_le_pow₀ (by omega)
  have hg : 16 ≤ j^4 := (show 16 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left hj 4)
  rw [pow_add]
  exact le_trans (by omega : 8*(j^A+1) ≤ j^A*16) (Nat.mul_le_mul_left _ hg)

lemma power_loss (hj : 2 ≤ j) (hm : 16*j ≤ m) :
    overlap m j (A+4) ≤ gap (overlap m j A) j := by
  have ht : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hm' : 1 ≤ m := by linarith
  unfold gap overlap
  rw [div_div]
  exact one_div_le_one_div_of_le (by positivity)
    ((mul_le_mul_of_nonneg_left (by linarith : 4*j ≤ m)
      (pow_nonneg (by linarith) _)).trans
      ((pow_succ _ _).ge.trans (pow_le_pow_right₀ hm' (by have := jump hj A; omega))))

lemma width_pow (hj : 2 ≤ j) (hu : 0 < u) :
    width u m j A ^ j = u * m^(j^A*j) := by
  have ht : (2:ℝ) ≤ j := by exact_mod_cast hj
  have ht' : (j:ℝ) ≠ 0 := by linarith
  rw [width,mul_pow,← rpow_mul_natCast hu.le,one_div,inv_mul_cancel₀ ht',rpow_one,← pow_mul]

lemma power_low (hj : 2 ≤ j) (hm : 16*j ≤ m) (hu : 0 < u)
    (hM : 0 ≤ M) (hm' : M ≤ m) :
    2*M^(2*j) * ((width u m j (A+4))⁻¹)^j * u + 2*(overlap m j A/16)^2 ≤
      (overlap m j A/4)^2 := by
  have ht : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hp : 1 ≤ m := by linarith only [ht,hm]
  have hq : 0 < m := by linarith only [hp]
  have hn : 2*j + j^A*2 + 2 ≤ j^(A+4)*j := by
    have h₁ := jump hj A
    have h₂ := Nat.mul_le_mul_right j h₁
    rw [Nat.mul_assoc, Nat.add_mul, one_mul] at h₂
    have hh := Nat.mul_le_mul_left (j^A) hj
    omega
  have ha : 16^2 * M^(2*j) * m^(j^A*2) ≤ m^(j^(A+4)*j) := by
    refine le_trans ?_ (pow_le_pow_right₀ hp hn)
    rw [pow_add,pow_add,mul_comm (_ * _) (m^2),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (pow_le_pow_left₀ (by norm_num) (by linarith only [ht,hm]) _)
      (pow_le_pow_left₀ hM hm' _) (by positivity) (by positivity)) (by positivity)
  have h : M^(2*j) * ((width u m j (A+4))⁻¹)^j * u ≤ (overlap m j A/16)^2 := by
    rw [inv_pow,width_pow hj hu,overlap]
    rw [pow_mul m (j^A) 2] at ha
    field_simp
    linarith only [ha]
  linarith only [h,sq_nonneg (overlap m j A)]

end LogRank.TangentArity.Prune

