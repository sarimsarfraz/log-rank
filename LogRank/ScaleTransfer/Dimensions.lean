module

public import LogRank.ScaleTransfer.Drop
public import LogRank.ScaleTransfer.Parameters

/-!
# Polynomial sizes for selection

The choice of precision was separated from this calculation. All
estimates here use ordinary integer powers of the same majorant.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


def sampleSize (S : ℕ) := S^128
def sampleCount (S : ℕ) := (sampleSize S)^2048
def signCount (S : ℕ) := S^14
def rounds (S : ℕ) := S^128
def mesh (S : ℕ) : ℝ := 1/(S:ℝ)^6
def pricePenalty (S : ℕ) : ℝ := (S:ℝ)^6
def rewardWeight (S : ℕ) : ℝ := (S:ℝ)^100
def centerCost (S : ℕ) : ℝ := ((S:ℝ)^8)^10

abbrev Cover {H G : Type} [Fintype H] [Fintype G]
    (Z : H × G → ℝ) (τ : ℝ) (S : ℕ) :=
  Centers Z (τ/100) (centerCost S)

namespace Regime

variable {K D R e τ F d : ℝ} {S J u q n : ℕ}
variable (r : Regime K D R e τ F d S J u q n)

include r

lemma hundred : 100 ≤ (S:ℝ) :=
  (by norm_num : (100:ℝ) ≤ 10^100).trans r.big

lemma four : 4 ≤ (S:ℝ) := r.op.trans r.op_le

lemma two : 2 ≤ (S:ℝ) := by linarith only [r.four]

lemma one : 1 ≤ (S:ℝ) := by linarith only [r.four]

lemma positive : 0 < (S:ℝ) := zero_lt_one.trans_le r.one

lemma radius : 0 < R := by linarith only [r.op]

lemma slack_unit : 1 ≤ F := (by norm_num [gap] : 1 ≤ gap).trans r.slack

lemma slack_pos : 0 < F := zero_lt_one.trans_le r.slack_unit

lemma major {m : ℕ} (h : m ≠ 0) : (S:ℝ) ≤ (S:ℝ)^m := le_self_pow₀ r.one h

lemma sample_size : (S:ℝ) ≤ sampleSize S := by
  rw [sampleSize,Nat.cast_pow]
  exact r.major (by decide)

lemma samples_pos : 0 < (sampleCount S:ℝ) := by
  have hh := r.positive.trans_le r.sample_size
  rw [sampleCount,Nat.cast_pow]
  exact pow_pos hh _

lemma small_signs : (signCount S:ℝ) ≤ sampleSize S := by
  simp only [signCount,sampleSize,Nat.cast_pow]
  exact pow_le_pow_right₀ r.one (by decide)

lemma penalty_pos : 0 < pricePenalty S := pow_pos r.positive _

lemma reward_pos : 0 < rewardWeight S := pow_pos r.positive _

lemma mesh_pos : 0 < mesh S := one_div_pos.mpr (pow_pos r.positive _)

lemma mesh_le : mesh S ≤ 1 := (div_le_one r.penalty_pos).mpr (one_le_pow₀ r.one)

lemma signs_large : 1 < (signCount S:ℝ)*mesh S^2 := by
  have hp := r.positive
  rw [signCount,Nat.cast_pow,mesh]
  field_simp
  nlinarith only [r.four]

lemma inverse_ratio : 1 ≤ (S:ℝ)^2 * (d/R) := by
  have hi : R/d ≤ (S:ℝ)^2 := by
    rw [div_eq_mul_one_div,sq]
    exact mul_le_mul r.op_le r.tol_inv (by have := r.tol; positivity) r.positive.le
  rwa [← div_le_iff₀ (div_pos r.tol r.radius),one_div,inv_div]

lemma penalty_ratio : 1 ≤ pricePenalty S*(d/R)^2 := by
  have he := pow_le_pow_left₀ (by norm_num) r.inverse_ratio 2
  rw [one_pow,mul_pow,← pow_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ r.one (by decide))
    (sq_nonneg _))

lemma mesh_error : 2*mesh S*R^2 ≤ d^2 := by
  have he := pow_le_pow_left₀ (by norm_num) r.inverse_ratio 2
  rw [one_pow,mul_pow,div_pow,← pow_mul,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos r.radius),
    one_mul] at he
  rw [mesh,mul_one_div,div_mul_eq_mul_div,div_le_iff₀ (pow_pos r.positive 6)]
  have h₂ : 2*(S:ℝ)^(2*2:ℕ) ≤ (S:ℝ)^6 := by
    rw [show (6:ℕ)=2+2*2 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (r.two.trans (r.major (by decide))) (by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right h₂ (sq_nonneg d)]

lemma sample_precision : 1/(sampleSize S:ℝ) ≤ d^2 := by
  have hi := pow_le_pow_left₀ (by have := r.tol; positivity) r.tol_inv 2
  rw [div_pow,one_pow] at hi
  have hh : (S:ℝ)^2 ≤ sampleSize S := by
    rw [sampleSize,Nat.cast_pow]
    exact pow_le_pow_right₀ r.one (by decide)
  rw [div_le_iff₀ (r.positive.trans_le r.sample_size),mul_comm]
  exact (div_le_iff₀ (sq_pos_of_pos r.tol)).mp (hi.trans hh)

lemma sample_loss : 1/(sampleSize S:ℝ) ≤ τ/100 :=
  r.sample_precision.trans ((pow_le_of_le_one r.tol.le
    (r.tol_le.trans (by linarith only [r.signal_le])) (by decide : 2 ≠ 0)).trans r.tol_le)

lemma cost_covered : centerCost S ≤ sampleSize S := by
  rw [centerCost,← pow_mul,sampleSize,Nat.cast_pow]
  exact pow_le_pow_right₀ r.one (by decide)

lemma entropy_allowance : pricePenalty S + centerCost S ≤ rewardWeight S*(τ/100) := by
  have hh := Fits.self r.two
  have h₁ := Fits.small r.two (by norm_num : (0:ℝ) ≤ 100) r.hundred
  have h₂ := Fits.small r.two (by have := r.signal; positivity) r.signal_inv
  have he := (((hh.pow 6).add ((hh.pow 8).pow 10)).mul (h₁.mul h₂)).upper
    (by decide : _ ≤ 100)
  rw [pricePenalty,centerCost,rewardWeight,← div_le_iff₀ (by have := r.signal; positivity)]
  rw [div_eq_mul_inv,inv_div,div_eq_mul_one_div]
  exact he

lemma low_cost {I : Type} [Fintype I] (hi : (Fintype.card I:ℝ) ≤ K^D) :
    logCard I ≤ (S:ℝ)^4 := by
  have hk : 1 ≤ K := by linarith only [r.size]
  have hk' : 0 < K := zero_lt_one.trans_le hk
  have hd : 0 ≤ D := zero_le_one.trans r.dim
  have he : 2+(Fintype.card I:ℝ) ≤ 3*K^D := by
    linarith only [hi,one_le_rpow hk hd]
  refine (log_le_log (by positivity) he).trans ?_
  rw [log_mul (by norm_num) (by positivity),log_rpow hk']
  have hc := Fits.small r.two (log_nonneg (by norm_num : (1:ℝ) ≤ 3))
    ((log_le_self (by norm_num)).trans (by linarith only [r.four]))
  exact (hc.add ((Fits.small r.two hd r.dim_le).mul
    (Fits.small r.two (log_nonneg hk) r.log_le))).upper (by decide)

lemma cover_exists {H G : Type} [Fintype H] [Fintype G]
    (hH : (Fintype.card H:ℝ) ≤ K^D) (hG : (Fintype.card G:ℝ) ≤ K^D)
    {Z : H × G → ℝ} (hz : vnorm Z ≤ R) :
    Nonempty (Cover Z τ S) := by
  have hs := r.major (by decide : 8 ≠ 0)
  have hh : Fits (S:ℝ) (logCard H) 4 := ⟨r.two,logCard_nn _,r.low_cost hH⟩
  refine centers_exist (r.hundred.trans hs)
    ((hh.sumType (Fits.unitType r.four)).upper (by decide))
    ((r.low_cost hG).trans (pow_le_pow_right₀ r.one (by decide))) hz ?_
  have h₁ := Fits.small r.two (by norm_num : (0:ℝ) ≤ 400) (by linarith only [r.big])
  have h₂ := Fits.small r.two r.radius.le r.op_le
  have h₃ := Fits.small r.two (by have := r.signal; positivity) r.signal_inv
  have he := ((h₁.mul h₂).mul h₃).upper (by decide : _ ≤ 8)
  have hp := r.positive
  have ht := r.signal
  field_simp at he ⊢
  linarith only [he]

end Regime

end LogRank.ScaleTransfer.Coord
