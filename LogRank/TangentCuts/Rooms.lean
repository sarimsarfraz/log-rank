module
public import LogRank.TangentCuts.Error

/-!
# Common thresholds for regularization, products and pencils
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut.Frame
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open TangentStates (exponent rate)
open scoped Classical Matrix Kronecker ComplexOrder

variable (a : Frame)

lemma room {n : ℕ} {f : ℝ} (hf : 0 ≤ f) (hu : f ≤ 100*a.T^4) (hn : n ≤ a.L+a.Lr) :
    f^n ≤ log a.k := by
  have ht := a.T0
  have h : f ≤ a.T^5 := by
    rw [pow_succ']
    exact hu.trans (mul_le_mul_of_nonneg_right
      (by linarith only [a.Tbig]) (pow_nonneg ht.le 4))
  refine (pow_le_pow_left₀ hf h n).trans ?_
  rw [← pow_mul]
  exact a.k_pow (by omega)

lemma room_reg : RegBudget a.k a.D (1/16) (1/8) 1 a.Lr := by
  refine ⟨a.hk,a.D1,by norm_num,by norm_num,by norm_num,?_⟩
  have hd := a.D0
  have h₁ : 0 ≤ log (2+1:ℝ) := log_nonneg (by norm_num)
  have h₂ : 0 ≤ log (2*a.D) := log_nonneg (by linarith only [a.D1])
  have h₃ : 0 < (1:ℝ)/8-1/16 := by norm_num
  refine a.room (by positivity) ?_ (by omega)
  rw [show (1:ℝ)/(1/8-1/16) = 16 by norm_num]
  linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 2+1),
    log_le_self (by positivity : 0 ≤ 2*a.D),a.D_up_T,one_le_pow₀ (n:=4) a.T1,
    le_self_pow₀ a.T1 (by decide : 4 ≠ 0)]

lemma room_many :
    (2+a.D+a.j+1+log (2/(1/a.X)))^a.L ≤ log a.k := by
  have hd := a.D0
  have hx := a.X0
  rw [one_div,div_inv_eq_mul]
  have h₁ : 0 ≤ log (2*a.X) := log_nonneg (by linarith only [a.X1])
  refine a.room (by positivity) ?_ (by omega)
  rw [log_mul (by norm_num) hx.ne']
  linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 2),a.D_up_T,a.j_up_T,a.logX,
    one_le_pow₀ (n:=4) a.T1,le_self_pow₀ a.T1 (by decide : 4 ≠ 0)]

lemma room_pencil :
    (2+a.D+1+log (2*a.X^10))^a.L ≤ log a.k := by
  have hd := a.D0
  have hx := a.X0
  have h₁ : 0 ≤ log (2*a.X^10) := log_nonneg (by linarith only [one_le_pow₀ (n:=10) a.X1])
  refine a.room (by positivity) ?_ (by omega)
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 2),a.D_up_T,a.logX,
    one_le_pow₀ (n:=4) a.T1,le_self_pow₀ a.T1 (by decide : 4 ≠ 0)]

lemma mult : 10*multiplier a.C a.D 1 ≤ a.S := by
  have h : a.C*(a.D+1) ≤ a.F^5 := by
    rw [pow_succ' a.F 4]
    exact mul_le_mul a.hC' a.D_plus (by linarith only [a.D1]) a.F0.le
  have hF : 10*a.F^5 ≤ a.T := by
    refine le_trans ?_ ((pow_le_pow_right₀ a.F1 (by decide : 6 ≤ 100)).trans a.hF')
    rw [pow_succ' a.F 5]
    exact mul_le_mul_of_nonneg_right (by linarith only [a.hF]) (pow_nonneg a.F0.le 5)
  unfold multiplier
  rw [div_one,← log_le_log_iff (by positivity) a.S0,log_mul (by norm_num)
    (exp_pos _).ne',log_exp]
  change log 10 + a.C*(a.D+1) ≤ a.T
  linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 10),h,hF,a.Tbig]

lemma loss : a.d * exp (-(a.k^(1/2:ℝ))) ≤ 1 := by
  have hs : a.S ≤ a.k^(1/2:ℝ) :=
    a.SX.trans (a.Xq.trans (rpow_le_rpow_of_exponent_le a.k1 (by norm_num)))
  rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _),← log_le_iff_le_exp a.d0]
  exact a.hd'.trans hs

lemma multiplier_cost :
    (2*multiplier a.C a.D 1)^2 + a.d*exp (-(a.k^(1/2:ℝ))) ≤ a.S^(4*a.j) := by
  have hp : 0 < multiplier a.C a.D 1 := exp_pos _
  refine le_trans ?_ (pow_le_pow_right₀ a.S1
    (show 2 ≤ 4*a.j by have := a.hj; omega))
  have h : (2*multiplier a.C a.D 1)^2 ≤ (a.S/2)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hp,a.mult]) _
  linarith only [h,a.loss,pow_le_pow_left₀ (by norm_num) a.hS 2]

lemma coeff_cost : a.P^2 * (gain a.C a.D a.j / a.d^a.j) ≤ a.b/2 := by
  have hp := a.P0
  have hx := a.X0
  have hd := a.d0
  have hs := a.S0
  have h : (multiplier a.C a.D 1)^(2*a.j) * 2^a.j ≤ a.P^6 := by
    have hm : 0 < multiplier a.C a.D 1 := exp_pos _
    refine (mul_le_mul (pow_le_pow_left₀ hm.le (by linarith only [a.mult,hm] :
      multiplier a.C a.D 1 ≤ a.S) _) (pow_le_pow_left₀
      (by norm_num) (by linarith only [a.hS] : 2 ≤ a.S) _) (by positivity)
      (by positivity)).trans ?_
    rw [P,← pow_add,← pow_mul]
    exact pow_le_pow_right₀ a.S1 (by have := a.hj'; omega)
  have ht : gain a.C a.D a.j ≤ 9*a.P^6 := by
    unfold gain coeff
    linarith only [h,one_le_pow₀ (n:=6) a.P1]
  have hq : 2*a.P^2 * gain a.C a.D a.j ≤ a.X^5 := by
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*a.P^2)).trans ?_
    rw [show 2*a.P^2*(9*a.P^6) = 18*a.P^8 by ring]
    refine (mul_le_mul_of_nonneg_left (a.P_X (by decide)) (by norm_num : (0:ℝ) ≤ 18)).trans ?_
    simpa using (a.X_boost (by norm_num : (18:ℝ) ≤ 1000) 1).trans (a.X_mono (by decide : 2 ≤ 5))
  unfold b
  field_simp
  linarith only [hq]

end LogRank.TangentArity.Cut.Frame

