module

public import LogRank.TangentBudget.Design

/-!
# Size of the fixed factors and of the number of blocks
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

lemma grade_poly : Poly (fun q => (q.grade:ℝ)) := by
  simp only [grade,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  exact (Poly.cnst (by norm_num)).mul (Poly.dim.add (Poly.cnst (by norm_num)))

lemma width_poly : Poly width :=
  (Poly.cnst (by norm_num)).mul (Poly.dim.add (Poly.cnst (by norm_num)))

lemma label_poly : Poly label := grade_poly.add (Poly.cnst (by norm_num))

lemma label_mod : Moderate label := label_poly.moderate fun _ => by simp [label]

lemma label_ge (q : Regime) : 1 ≤ q.label := label_mod.ge q
lemma width_ge (q : Regime) : 2 ≤ q.width := by unfold width; linarith [q.cast]
lemma grade_ge (q : Regime) : 1 ≤ q.grade := by unfold grade; omega

lemma double_mod : Moderate (fun q => 2*(q.grade:ℝ)+1) :=
  (((Poly.cnst (by norm_num)).mul grade_poly).add (Poly.cnst (by norm_num))).moderate
    fun _ => by simp

lemma ratio_poly : Poly (fun q => ratio q.width) :=
  (Poly.cnst (by norm_num)).add (width_poly.div (by norm_num [rate]))

lemma ratio_ge (q : Regime) : 1 ≤ ratio q.width := by
  unfold ratio rate
  linarith [q.width_ge]

lemma levels_poly : Poly (fun q => (levels q.width:ℝ)) := by
  have h := ((Poly.cnst (by norm_num : (0:ℝ) ≤ 100)).mul ratio_poly).logarithm
    (fun q => by linarith [q.ratio_ge])
  simp only [levels,Nat.cast_add,Nat.cast_ofNat]
  exact (Poly.cnst (by norm_num)).add (h.div (log_nonneg (by norm_num))).ceil

end Regime

namespace Rates
variable (c : Rates)

lemma coefficient_mod : Moderate c.coefficient :=
  ((Poly.cnst (zero_le_one.trans c.hc₀)).mul (Poly.dim.add (Poly.cnst zero_le_one))).exponential

lemma loss_mod : Moderate c.loss := by
  have hl : ∀ q, 1 ≤ c.loss q := fun q =>
    (one_le_inv₀ (residualGain_pos _ _)).mpr (residualGain_le_one _ _)
  have hm := ((Moderate.cnst (by norm_num : (1:ℝ) ≤ 2)).mul c.coefficient_mod).mul
    Regime.label_mod
  refine ⟨hl,(((Poly.cnst (by norm_num : (0:ℝ) ≤ 50000)).mul
    (Regime.label_poly.pow 3)).mul hm.cost).le (fun q => log_nonneg (hl q)) ?_⟩
  intro q
  apply le_trans _ (residualGain_cost q.grade (c.coefficient_mod.ge q))
  apply log_le_log (zero_lt_one.trans_le (hl q))
  unfold loss
  rw [div_eq_mul_inv]
  exact le_mul_of_one_le_left (inv_nonneg.mpr (residualGain_pos _ _).le) (by norm_num)

lemma delta_mod : Moderate (fun q => 8*c.loss q) :=
  (Moderate.cnst (by norm_num)).mul c.loss_mod

lemma delta_pos (q : Regime) : 0 < c.delta q := inv_pos.mpr (c.delta_mod.pos q)

lemma delta_le (q : Regime) : c.delta q ≤ 1/4 := by
  unfold delta
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [c.loss_mod.ge q])

lemma size_poly : Poly c.size := by
  unfold size
  simp only [TangentCoarse.size,delta,div_inv_eq_mul]
  exact (Regime.width_poly.add Poly.loglog).add
    ((Moderate.cnst (by norm_num)).mul c.delta_mod).cost

lemma W_mod : Moderate c.W :=
  (Moderate.cnst (by norm_num)).mul (c.size_poly.pow c.B).exponential

lemma W_ge (q : Regime) : 8 ≤ c.W q :=
  le_mul_of_one_le_right (by norm_num) ((c.size_poly.pow c.B).exponential.ge q)

lemma G₀_mod : Moderate c.G₀ :=
  (Moderate.cnst (by norm_num)).mul
    (((Poly.cnst (zero_le_one.trans c.hc)).mul
      (((Poly.cnst (by norm_num)).mul Regime.width_poly).add (Poly.cnst zero_le_one))).div
        (by norm_num [rate])).exponential

lemma naming_mod : Moderate (fun q => (2+q.width)^c.B) :=
  (((Poly.cnst (by norm_num)).add Regime.width_poly).moderate
    fun q => by linarith [q.width_ge]).pow c.B

lemma G_mod : Moderate c.G :=
  (((((Moderate.cnst (by norm_num)).mul Regime.label_mod).mul c.naming_mod).mul c.G₀_mod).mul
    c.W_mod).pow 8

lemma R_mod : Moderate c.R :=
  ((Moderate.cnst (by norm_num)).mul c.G₀_mod).mul c.W_mod

lemma h_mod : Moderate c.h :=
  (((Moderate.cnst (by norm_num)).mul c.R_mod).mul c.W_mod).pow 2

lemma radius_poly : Poly c.radius :=
  (((Poly.cnst (by norm_num)).add Regime.grade_poly).add c.h_mod.cost).add
    ((Poly.cnst (by norm_num)).mul c.G_mod.cost)

lemma radius_ge (q : Regime) : 64 ≤ c.radius q := by
  unfold radius
  linarith only [c.h_mod.cost.nn q,c.G_mod.cost.nn q,Nat.cast_nonneg (α := ℝ) q.grade]

lemma N_poly : Poly (fun q => (c.N q:ℝ)) := (c.radius_poly.pow 3).ceil

lemma N_mod : Moderate (fun q => (c.N q:ℝ)) :=
  c.N_poly.moderate fun q =>
    (one_le_pow₀ (by linarith [c.radius_ge q] : 1 ≤ c.radius q)).trans (Nat.le_ceil _)

end Rates

end LogRank.TangentBudget
