module

public import LogRank.TangentBudget.Factors

/-!
# End of the coefficient and projected-product recurrences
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

lemma cube_decay {x y : ℝ} (hx : 1 ≤ x) (hy : x^3 ≤ y) :
    y^(-0.4:ℝ) ≤ x⁻¹ := by
  have hp := zero_lt_one.trans_le hx
  refine (rpow_le_rpow_of_nonpos (by positivity) hy (by norm_num : (-0.4:ℝ) ≤ 0)).trans ?_
  rw [← rpow_natCast,← rpow_mul hp.le,← rpow_neg_one]
  exact rpow_le_rpow_of_exponent_le hx (by norm_num)

namespace Rates
variable (c : Rates) (q : Regime)

lemma reserve : 16*c.R q*q.label*c.W q ≤ c.P q := by
  have h : 1 ≤ c.spread q*c.Z q^2 := (c.spread_mod.mul (c.Z_mod.pow 2)).ge q
  rw [P,mul_assoc (16*c.R q*q.label*c.W q)]
  exact le_mul_of_one_le_right (by
    have := c.R_mod.pos q
    have := Regime.label_mod.pos q
    have := c.W_mod.pos q
    positivity) h

lemma reserve_bad : 3*c.spread q*c.Z q^2 ≤ c.P q := by
  have hr : 3 ≤ 16*c.R q*q.label*c.W q := by
    have h := ((c.R_mod.mul Regime.label_mod).mul c.W_mod).ge q
    linarith only [h]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr (c.spread_mod.pos q).le) (sq_nonneg _)

lemma T_bound : c.h q*c.P q ≤ c.T q := Nat.le_ceil _

lemma h_le : c.h q ≤ c.T q :=
  (le_mul_of_one_le_right (c.h_mod.pos q).le (c.P_mod.ge q)).trans (c.T_bound q)

lemma initial_degree : c.size q ^ c.U ≤ log (c.first q) := by
  have he := (le_mul_of_one_le_right (exp_pos (c.size q^c.U)).le
    (one_le_pow₀ (n := 3) (c.P_mod.ge q))).trans (Nat.le_ceil _)
  exact (le_log_iff_exp_le (c.first_mod.pos q)).mpr he

lemma first_bound : c.P q ^ 3 ≤ c.first q :=
  (le_mul_of_one_le_left (pow_nonneg (c.P_mod.pos q).le 3)
    ((c.size_poly.pow c.U).exponential.ge q)).trans (Nat.le_ceil _)

lemma step_bound : (c.plan q).s ≤ (c.P q)⁻¹ := by
  change c.h q / c.T q ≤ _
  rw [div_le_iff₀ (c.T_mod.pos q),le_inv_mul_iff₀ (c.P_mod.pos q),mul_comm]
  exact c.T_bound q

lemma err_bound : (c.plan q).err ≤ 3*(c.P q)⁻¹ := by
  have hp := c.P_mod.ge q
  have h₁ := cube_decay hp (c.first_bound q)
  have h₂ := c.step_bound q
  have h₃ : ((c.P q)⁻¹)^2 ≤ (c.P q)⁻¹ :=
    pow_le_of_le_one (inv_nonneg.mpr (zero_le_one.trans hp))
      (inv_le_one_of_one_le₀ hp) (by decide)
  change (c.first q:ℝ)^(-0.4:ℝ) + ((c.P q)⁻¹)^2 + (c.plan q).s ≤ _
  linarith only [h₁,h₂,h₃]

lemma steps_time : ((c.N q*c.T q:ℕ):ℝ)*(c.plan q).s = (c.N q:ℝ)*c.h q := by
  have ht := c.T_mod.pos q
  change ((c.N q*c.T q:ℕ):ℝ)*(c.h q / c.T q) = _
  rw [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ ht.ne']

lemma coefficient_bound :
    ((q.grade:ℝ)+1)^2 * (c.plan q).a (c.N q*c.T q) q.grade ≤ c.H q ^ 2 := by
  have he : (c.plan q).a (c.N q*c.T q) q.grade = 4*c.height q ^ q.grade := by
    rw [Plan.a,curve,← mul_assoc ((c.N q*c.T q:ℕ):ℝ),steps_time]
    rfl
  rw [he]
  have hp := Regime.label_mod.pos q
  calc
    _ = (2*q.label)^2 * c.height q ^ q.grade := by unfold Regime.label; ring
    _ ≤ (2*q.label)^2 * (c.height q ^ q.grade)^2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ (c.height_mod.ge q))
        (by decide)) (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

lemma product_eq : (2*(q.grade:ℝ)+1)^2 * (c.plan q).b (c.N q*c.T q) (2*q.grade) =
    c.spread q * (c.plan q).err := by
  have he : ((c.N q*c.T q:ℕ):ℝ)*((c.plan q).s*(c.plan q).C₃) = c.shift q := by
    rw [← mul_assoc,steps_time]
    rfl
  rw [Plan.b,forced,curve,he,← mul_assoc ((c.N q*c.T q:ℕ):ℝ),
    ← mul_assoc ((c.N q*c.T q:ℕ):ℝ),he,spread]
  change _ * (_ * _ * (1+c.shift q)^(2*q.grade)) = _
  rw [show (c.plan q).H = c.H q from rfl]
  ring

lemma product_bound : (2*(q.grade:ℝ)+1)^2 * (c.plan q).b (c.N q*c.T q) (2*q.grade) ≤
    ((c.Z q)⁻¹)^2 := by
  rw [c.product_eq]
  refine (mul_le_mul_of_nonneg_left (c.err_bound q) (c.spread_mod.pos q).le).trans ?_
  rw [← mul_assoc,mul_inv_le_iff₀ (c.P_mod.pos q),inv_pow,le_inv_mul_iff₀]
  · linarith only [c.reserve_bad q]
  exact pow_pos (c.Z_mod.pos q) _

end Rates

end LogRank.TangentBudget
