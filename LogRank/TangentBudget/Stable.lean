module

public import LogRank.TangentBudget.Factors

/-!
# Thresholds for concentration and for trial costs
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

lemma moderate_shift {f d g : Regime → ℝ}
    (hf : Moderate f) (hd : Moderate d) (hg : Poly g) (hp : ∀ q, 0 < g q) :
    ∀ᶠ q in large, f q * q.K^(-(g q)⁻¹ / 3) ≤ ((d q)⁻¹)^2 := by
  have hh := (hf.mul (hd.pow 2)).narrow
    ((Poly.cnst (by norm_num : (0:ℝ) ≤ 3)).mul hg) (fun q => mul_pos (by norm_num) (hp q))
  filter_upwards [hh] with q hq
  have h := hd.pos q
  have ht : 0 < q.K^((3*g q)⁻¹) := rpow_pos_of_pos q.pos _
  rw [show -(g q)⁻¹ / 3 = -(3*g q)⁻¹ by rw [_root_.mul_inv_rev]; ring,rpow_neg q.pos.le]
  rw [mul_inv_le_iff₀ ht,inv_pow,le_inv_mul_iff₀ (by positivity),mul_comm]
  exact hq

namespace Rates
variable (c : Rates)

lemma rescale :
    ∀ᶠ q in large, ∀ r : ℝ, (8*c.H q)^4 * q.K^(r-(c.gap q)⁻¹/2) ≤ q.K^r := by
  have hf := ((Moderate.cnst (by norm_num : (1:ℝ) ≤ 8)).mul c.H_mod).pow 4
  have hg := (Poly.cnst (by norm_num : (0:ℝ) ≤ 2)).mul c.gap_poly
  filter_upwards [hf.narrow hg (fun q => mul_pos (by norm_num) (c.gap_pos q))] with q hq r
  refine (mul_le_mul_of_nonneg_right hq (rpow_pos_of_pos q.pos _).le).trans_eq ?_
  rw [← rpow_add q.pos,_root_.mul_inv_rev]
  congr 1
  ring

lemma stable :
    ∀ᶠ q in large, 10^4*(8*c.H q)^2*q.K^(-(c.gap q)⁻¹/3) ≤
      min ((c.delta q)^2) (((c.cov q)⁻¹)^2) := by
  have hf := (Moderate.cnst (by norm_num : (1:ℝ) ≤ 10^4)).mul
    (((Moderate.cnst (by norm_num : (1:ℝ) ≤ 8)).mul c.H_mod).pow 2)
  filter_upwards [moderate_shift hf c.delta_mod c.gap_poly c.gap_pos,
    moderate_shift hf c.cov_mod c.gap_poly c.gap_pos] with q hd hc
  exact le_min hd hc

lemma restriction_mod :
    Moderate (fun q => 1 + 2*log (10^4*c.G q*c.W q)) := by
  have he := ((Moderate.cnst (by norm_num : (1:ℝ) ≤ 10^4)).mul c.G_mod).mul c.W_mod
  exact ((Poly.cnst zero_le_one).add ((Poly.cnst (by norm_num)).mul he.cost)).moderate
    fun q => le_add_of_nonneg_right (mul_nonneg (by norm_num) (he.cost.nn _))

lemma cost :
    ∀ᶠ q in large, (c.T q:ℝ)*(q.K^(2*rate) + 2*log (10^4*c.G q/(c.W q)⁻¹)) ≤
      q.K^(0.05:ℝ) := by
  filter_upwards [(c.T_mod.mul c.restriction_mod).room (by norm_num : (0:ℝ) < 0.01)]
    with q hq
  have h : 1 ≤ q.K^(2*rate) := one_le_rpow q.one (by norm_num [rate])
  have he := ((Moderate.cnst (by norm_num : (1:ℝ) ≤ 10^4)).mul c.G_mod).mul c.W_mod
  rw [div_inv_eq_mul]
  calc
    _ ≤ (c.T q:ℝ)*(1 + 2*log (10^4*c.G q*c.W q))*q.K^(2*rate) := by
      rw [mul_assoc (c.T q:ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [le_mul_of_one_le_right (he.cost.nn q) h]
    _ ≤ q.K^(0.01:ℝ)*q.K^(2*rate) :=
      mul_le_mul_of_nonneg_right hq (zero_le_one.trans h)
    _ ≤ _ := by
      rw [← rpow_add q.pos]
      exact rpow_le_rpow_of_exponent_le q.one (by norm_num [rate])

end Rates

end LogRank.TangentBudget
