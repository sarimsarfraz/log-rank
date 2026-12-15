module

public import LogRank.TangentBudget.Endpoint

/-!
# The metric, gain and approximation inequalities
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open Filter
open TangentCoarse (rate levels ratio)
open TangentQuantum (growth)

namespace Rates
variable (c : Rates) (q : Regime)

lemma signal : c.delta q = residualGain q.grade (c.coefficient q) / 8 := by
  rw [delta,loss,_root_.mul_inv_rev,inv_inv,div_eq_mul_inv]

lemma accuracy :
    c.H q ^ 2 * (c.Y q)⁻¹ ≤ residualGain q.grade (c.coefficient q) * (1/2)^2 := by
  have hp := c.H_mod.pos q
  have hv := c.loss_mod.pos q
  rw [show residualGain q.grade (c.coefficient q) = (c.loss q)⁻¹ from (inv_inv _).symm,Y]
  field_simp
  norm_num

lemma gain : 8*(c.W q)⁻¹ = TangentCoarse.gain q.K q.width (c.delta q) c.B := by
  rw [TangentCoarse.gain,exp_neg,W,_root_.mul_inv_rev,mul_left_comm,mul_inv_cancel₀ (by norm_num),
    mul_one]
  rfl

lemma markov :
    (10^6*((q.grade:ℝ)+1)*(2+q.width)^c.B*c.G₀ q/(c.W q)⁻¹)^8 ≤ c.G q := by
  rw [div_inv_eq_mul]
  exact le_rfl

lemma R_lower : 2*c.W q ≤ c.R q := by
  unfold R
  exact mul_le_mul_of_nonneg_right (by linarith [c.G₀_mod.ge q]) (c.W_mod.pos _).le

lemma covariance : (c.cov q)⁻¹*c.G q ≤ (c.W q)⁻¹ / 2 := by
  have hr := c.R_mod.pos q
  have hg := c.G_mod.pos q
  have hw := c.W_mod.pos q
  rw [cov]
  field_simp
  linarith only [c.R_lower q]

lemma clip : 2/c.R q^2+((c.cov q)⁻¹)^2 ≤ ((c.W q)⁻¹/(4*c.G₀ q))^2 := by
  have hr := c.R_mod.pos q
  have hg := c.G₀_mod.pos q
  have hw := c.W_mod.pos q
  have h : c.R q ≤ c.cov q := le_mul_of_one_le_right hr.le (c.G_mod.ge q)
  have he : (c.cov q)⁻¹ ≤ (c.R q)⁻¹ := (inv_le_inv₀ (c.cov_mod.pos q) hr).mpr h
  have ht : (c.W q)⁻¹/(4*c.G₀ q) = 4/c.R q := by
    rw [R]
    field_simp
    ring
  rw [ht]
  refine (add_le_add_right (pow_le_pow_left₀ (inv_nonneg.mpr (c.cov_mod.pos q).le) he 2)
    _).trans ?_
  field_simp
  norm_num

lemma perturb : 16*c.R q*((q.grade:ℝ)+1)*(c.P q)⁻¹ ≤ (c.W q)⁻¹ := by
  rw [mul_inv_le_iff₀ (c.P_mod.pos q),le_inv_mul_iff₀ (c.W_mod.pos q),mul_comm]
  exact c.reserve q

lemma double : 8*c.R q ≤ (c.W q)⁻¹ * √(c.h q) := by
  have hr := c.R_mod.pos q
  have hw := c.W_mod.pos q
  rw [h,sqrt_sq (by positivity),le_inv_mul_iff₀ hw,mul_comm]

lemma compress : c.G q*c.H q*(c.fine q)⁻¹ ≤ (c.P q)⁻¹ := by
  rw [mul_inv_le_iff₀ (c.fine_mod.pos q),le_inv_mul_iff₀ (c.P_mod.pos q)]
  have he : 1 ≤ 8*c.W q*c.last q := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (c.W_mod.ge q)) (c.last_mod.ge q)
  have hh := c.H_mod.pos q
  have hg := c.G_mod.pos q
  have hp := c.P_mod.pos q
  unfold fine
  exact (le_mul_of_one_le_right (by positivity) he).trans_eq (by ring)

lemma epsilon_le : (c.fine q)⁻¹ ≤ (c.W q)⁻¹/8 := by
  have h : 1 ≤ c.G q*c.H q*c.P q*c.last q :=
    (((c.G_mod.mul c.H_mod).mul c.P_mod).mul c.last_mod).ge q
  rw [div_eq_mul_inv,← _root_.mul_inv_rev]
  have hw := c.W_mod.pos q
  apply (inv_le_inv₀ (c.fine_mod.pos q) (by positivity : 0 < 8*c.W q)).mpr
  unfold fine
  exact (le_mul_of_one_le_right (by positivity) h).trans_eq (by ring)

lemma fine_ge : c.last q ≤ c.fine q := by
  have h : 1 ≤ 8*c.W q*c.G q*c.H q*c.P q :=
    ((((Moderate.cnst (by norm_num)).mul c.W_mod).mul c.G_mod).mul c.H_mod).mul
      c.P_mod |>.ge q
  exact le_mul_of_one_le_left (c.last_mod.pos _).le h

lemma precision {m : ℕ} (hm : (c.plan q).possible c.B m) :
    (c.fine q)⁻¹ ≤ (m:ℝ)^(-0.225:ℝ) ∧ (m:ℝ)^(-0.225:ℝ) ≤ 1 := by
  have hu : (1:ℝ) ≤ m :=
    (c.first_mod.ge q).trans (Nat.cast_le.mpr hm.1)
  have hl : (m:ℝ) ≤ c.last q := hm.2
  constructor
  · rw [rpow_neg (by positivity)]
    apply (inv_le_inv₀ (c.fine_mod.pos q) (by positivity)).mpr
    have ht := rpow_le_rpow_of_exponent_le hu (by norm_num : (0.225:ℝ) ≤ 1)
    rw [rpow_one] at ht
    exact ht.trans (hl.trans (c.fine_ge q))
  exact rpow_le_one_of_one_le_of_nonpos hu (by norm_num)

end Rates

end LogRank.TangentBudget
