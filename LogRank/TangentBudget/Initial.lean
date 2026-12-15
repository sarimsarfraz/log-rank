module

public import LogRank.TangentBudget.Factors

/-!
# The dimension and relative-comparison thresholds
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

namespace Regime

lemma terminal (q : Regime) : q.K^((q.D:ℝ)+1-(q.grade:ℝ)*rate/2) < 1 := by
  apply rpow_lt_one_of_one_lt_of_neg (by linarith [q.two])
  unfold grade rate
  push_cast
  linarith [q.cast]

lemma dimension :
    ∀ᶠ q : Regime in large, (2*(q.grade:ℝ)+2)^2 * (q.K^(q.D+1))^2 ≤ q.K^q.width := by
  have hf := ((double_mod.add (Moderate.cnst le_rfl)).pow 2).room (a := 1) zero_lt_one
  filter_upwards [hf] with q hq
  rw [show 2*(q.grade:ℝ)+1+1 = 2*q.grade+2 by ring,rpow_one] at hq
  refine (mul_le_mul_of_nonneg_right hq (sq_nonneg _)).trans ?_
  rw [← pow_mul,← pow_succ',← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le q.one
  unfold width
  push_cast
  linarith [q.cast]

lemma product_mod : Moderate (fun q => productBound q.grade) :=
  label_mod.mul ((Moderate.cnst (by norm_num)).power grade_poly)

end Regime

namespace Rates
variable (c : Rates)

lemma relative (L₀ : ℕ) :
    ∀ᶠ q in large, (2+(q.D:ℝ)+log (2/(c.Y q)⁻¹))^L₀ ≤ log q.K := by
  simp only [div_inv_eq_mul]
  exact ((((Poly.cnst (by norm_num)).add Poly.dim).add
    ((Moderate.cnst (by norm_num)).mul c.Y_mod).cost).pow L₀).room

lemma projection :
    ∀ᶠ q in large, 9*(c.Z q)⁻¹ + productBound q.grade*c.H q^2*q.K^(-(1/16:ℝ)) ≤
      residualGain q.grade (c.coefficient q) * (1/2)^2 := by
  have hf := (((Moderate.cnst (by norm_num : (1:ℝ) ≤ 8)).mul
    Regime.product_mod).mul (c.H_mod.pow 2)).mul c.loss_mod
  filter_upwards [hf.room (by norm_num : (0:ℝ) < 1/16)] with q hq
  have hv := c.loss_mod.pos q
  have hk : 0 < q.K^(1/16:ℝ) := rpow_pos_of_pos q.pos _
  have he : productBound q.grade*c.H q^2*q.K^(-(1/16:ℝ)) ≤ (c.loss q)⁻¹/8 := by
    rw [rpow_neg q.pos.le]
    field_simp
    linarith only [hq]
  rw [Z,_root_.mul_inv_rev,
    show residualGain q.grade (c.coefficient q) = (c.loss q)⁻¹ from (inv_inv _).symm]
  linarith only [he,inv_pos.mpr hv]

lemma sigma (q : Regime) : (c.gap q)⁻¹ ≤ 1/(10^4*((levels q.width:ℝ)+1)) := by
  rw [← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  unfold gap
  have hl := Nat.cast_nonneg (α := ℝ) (levels q.width)
  exact le_trans (by linarith) (le_mul_of_one_le_right (by positivity)
    (by simp : (1:ℝ) ≤ (c.N q:ℝ)+1))

lemma block_gap (q : Regime) :
    100*((levels q.width:ℝ)+2)*((c.N q:ℝ)+1)*(c.gap q)⁻¹ ≤ 1/100 := by
  rw [mul_inv_le_iff₀ (c.gap_pos q),gap]
  have h : 0 ≤ ((levels q.width:ℝ)+2)*((c.N q:ℝ)+1) := by positivity
  linarith only [h]

lemma log_gap :
    ∀ᶠ q in large, 10^7/(c.gap q)⁻¹ ≤ log q.K := by
  simp only [div_inv_eq_mul]
  exact ((Poly.cnst (by norm_num)).mul c.gap_poly).room

lemma regularize (J : ℕ) :
    ∀ᶠ q in large, (2 + log (2+1) + log (2*q.width) + 1/(c.gap q)⁻¹)^J ≤ log q.K := by
  simp only [div_inv_eq_mul,one_mul]
  have hw := ((Poly.cnst (by norm_num : (0:ℝ) ≤ 2)).mul Regime.width_poly).logarithm
    (fun q => by linarith [q.width_ge])
  exact ((((Poly.cnst (by norm_num)).add (Poly.cnst (log_nonneg (by norm_num)))).add
    hw).add c.gap_poly).pow J |>.room

end Rates

end LogRank.TangentBudget
