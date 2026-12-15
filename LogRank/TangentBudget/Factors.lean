module

public import LogRank.TangentBudget.Base

/-!
# Size of all scheduled factors and reciprocal tolerances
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
variable (c : Rates)

lemma height_mod : Moderate c.height :=
  (Moderate.cnst le_rfl).add ((c.N_mod.mul c.h_mod).mul (c.G_mod.pow 2))

lemma H_mod : Moderate c.H :=
  ((Moderate.cnst (by norm_num)).mul Regime.label_mod).mul
    (c.height_mod.power Regime.grade_poly)

lemma H_ge (q : Regime) : 2 ≤ c.H q :=
  le_trans (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2) q.label_ge)
    (le_mul_of_one_le_right (mul_nonneg (by norm_num) (zero_le_one.trans q.label_ge))
      (one_le_pow₀ (c.height_mod.ge q)))

lemma C₃_mod : Moderate c.C₃ :=
  ((((Moderate.cnst (by norm_num)).mul Regime.label_mod).mul
    ((Moderate.cnst (by norm_num)).power Regime.grade_poly)).mul c.G_mod).pow 20

lemma gap_poly : Poly c.gap :=
  ((Poly.cnst (by norm_num)).mul (Regime.levels_poly.add (Poly.cnst (by norm_num)))).mul
    (c.N_poly.add (Poly.cnst zero_le_one))

lemma gap_ge (q : Regime) : 1 ≤ c.gap q := by
  unfold gap
  have h := Nat.cast_nonneg (α := ℝ) (levels q.width)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith)) (by simp)

lemma gap_pos (q : Regime) : 0 < c.gap q := zero_lt_one.trans_le (c.gap_ge q)

lemma Y_mod : Moderate c.Y :=
  ((Moderate.cnst (by norm_num)).mul (c.H_mod.pow 2)).mul c.loss_mod

lemma Z_mod : Moderate c.Z := (Moderate.cnst (by norm_num)).mul c.loss_mod

lemma cov_mod : Moderate c.cov := c.R_mod.mul c.G_mod

lemma shift_mod : Moderate c.shift := (c.N_mod.mul c.h_mod).mul c.C₃_mod

lemma spread_mod : Moderate c.spread :=
  (((Regime.double_mod.pow 2).mul c.shift_mod).mul (c.H_mod.pow 4)).mul
    (((Moderate.cnst le_rfl).add c.shift_mod).power (k := fun q => 2*q.grade)
      (by simp only [Nat.cast_mul,Nat.cast_ofNat]
          exact (Poly.cnst (by norm_num)).mul Regime.grade_poly))

lemma P_mod : Moderate c.P :=
  (((((Moderate.cnst (by norm_num)).mul c.R_mod).mul Regime.label_mod).mul c.W_mod).mul
    c.spread_mod).mul (c.Z_mod.pow 2)

lemma T_mod : Moderate (fun q => (c.T q:ℝ)) := (c.h_mod.mul c.P_mod).ceil

lemma first_mod : Moderate (fun q => (c.first q:ℝ)) :=
  ((c.size_poly.pow c.U).exponential.mul (c.P_mod.pow 3)).ceil

lemma last_mod : Moderate c.last :=
  c.first_mod.rpow (Regime.ratio_poly.pow c.B)

lemma fine_mod : Moderate c.fine :=
  (((((Moderate.cnst (by norm_num)).mul c.W_mod).mul c.G_mod).mul c.H_mod).mul
    c.P_mod).mul c.last_mod

lemma N_pos (q : Regime) : 1 ≤ c.N q := by exact_mod_cast c.N_mod.ge q
lemma T_pos (q : Regime) : 1 ≤ c.T q := by exact_mod_cast c.T_mod.ge q
lemma first_pos (q : Regime) : 1 ≤ c.first q := by exact_mod_cast c.first_mod.ge q

end Rates

end LogRank.TangentBudget
