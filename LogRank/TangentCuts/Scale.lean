module
public import LogRank.TangentCuts.Frame

/-!
# Power bounds for the comparison threshold and precision
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut.Frame
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open TangentStates (exponent rate)
open scoped Classical Matrix Kronecker ComplexOrder

variable (a : Frame)

lemma SP : a.S ≤ a.P := le_self_pow₀ a.S1 (by have := a.hp; omega)
lemma P1 : 1 ≤ a.P := a.S1.trans a.SP
lemma P0 : 0 < a.P := zero_lt_one.trans_le a.P1
lemma P_big : 1000 ≤ a.P := a.hS.trans a.SP
lemma P_X {n : ℕ} (hn : n ≤ 10000) : a.P^n ≤ a.X := by
  rw [X,← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le a.P1 (by
    have h : (n:ℝ) ≤ 10000 := by exact_mod_cast hn
    linarith only [a.exp1,h])
lemma PX : a.P ≤ a.X := by simpa using a.P_X (n := 1) (by decide)
lemma X1 : 1 ≤ a.X := a.P1.trans a.PX
lemma X0 : 0 < a.X := zero_lt_one.trans_le a.X1
lemma X_big : 1000 ≤ a.X := a.P_big.trans a.PX
lemma SX : a.S ≤ a.X := a.SP.trans a.PX
lemma δ0 : 0 < a.δ := one_div_pos.mpr (pow_pos a.P0 _)
lemma δ2 : a.δ^2 = 1/a.P^2000 := by rw [δ,div_pow,one_pow,← pow_mul]
lemma δ4 : a.δ^4 = 1/a.P^4000 := by rw [δ,div_pow,one_pow,← pow_mul]
lemma δ4_low : 1/a.X ≤ a.δ^4 := by
  rw [a.δ4]
  exact one_div_le_one_div_of_le (pow_pos a.P0 _) (a.P_X (by decide))

lemma lower : (2*(a.m:ℝ))^(exponent a.D) ≤ a.X := by
  have h : 2*(a.m:ℝ) ≤ a.P := by
    refine le_trans ?_ (pow_le_pow_right₀ a.S1 a.hp)
    nlinarith only [a.hm',a.hS,sq_nonneg (a.S-1)]
  exact (rpow_le_rpow (by positivity) h a.exp0.le).trans
    (rpow_le_rpow_of_exponent_le a.P1 (by linarith only [a.exp1] :
      exponent a.D ≤ 10000*exponent a.D))

lemma threshold : (a.P^2)^2 * a.X^(-rate a.D) < a.δ^4 := by
  have he : 10000*exponent a.D * (-rate a.D) = -1000000 := by
    have h := a.exp0
    unfold rate
    field_simp
    ring
  rw [X,← rpow_mul a.P0.le,he,rpow_neg a.P0.le,a.δ4,← pow_mul,
    ← rpow_natCast,← rpow_natCast a.P 4000,← rpow_neg a.P0.le,one_div,
    ← rpow_neg a.P0.le,← rpow_add a.P0]
  exact rpow_lt_rpow_of_exponent_lt (by linarith only [a.P_big]) (by norm_num)

lemma logP : log a.P ≤ a.T^2 := by
  rw [P,log_pow,sq]
  exact mul_le_mul_of_nonneg_right (a.hp'.trans a.FT) a.T0.le

lemma logX : log a.X ≤ a.T^4 := by
  rw [X,log_rpow a.P0,show a.T^4 = a.T*a.T*a.T^2 by ring]
  exact mul_le_mul (mul_le_mul (by linarith only [a.Tbig]) a.exp_up a.exp0.le a.T0.le)
    a.logP (log_nonneg a.P1) (by have h := a.T0; positivity)

lemma Xq : a.X ≤ a.q := by
  rw [q,← log_le_log_iff a.X0 (rpow_pos_of_pos a.k0 _),log_rpow a.k0]
  have h : 100000*a.T^4 ≤ log a.k := by
    refine le_trans ?_ (a.k_pow (n := 5) (by omega))
    rw [pow_succ' _ 4]
    exact mul_le_mul_of_nonneg_right (by linarith only [a.Tbig]) (by have h := a.T0; positivity)
  linarith only [h,a.logX]

lemma q1 : 1 ≤ a.q := a.X1.trans a.Xq
lemma q0 : 0 < a.q := zero_lt_one.trans_le a.q1
lemma X_budget : a.X ≤ (a.k^(1/16:ℝ))^(4*(a.D+1)) := by
  rw [← rpow_mul a.k0.le]
  refine a.Xq.trans (rpow_le_rpow_of_exponent_le a.k1 ?_)
  linarith only [a.D1]

lemma X_small : a.k^(-(1/6:ℝ)) ≤ 1/a.X^100 := by
  rw [rpow_neg a.k0.le,← one_div]
  refine one_div_le_one_div_of_le (pow_pos a.X0 _)
    ((pow_le_pow_left₀ a.X0.le a.Xq _).trans ?_)
  rw [q,← rpow_mul_natCast a.k0.le]
  exact rpow_le_rpow_of_exponent_le a.k1 (by norm_num)

lemma compare : exponent a.D ≤ log (a.k^(1/16:ℝ)) := by
  rw [log_rpow a.k0]
  have h := (mul_le_mul_of_nonneg_right (by linarith only [a.Tbig] : 16 ≤ a.T) a.T0.le)
  rw [← sq] at h
  linarith only [a.exp_up,h,a.k_pow (n:=2) (by omega)]

end LogRank.TangentArity.Cut.Frame

