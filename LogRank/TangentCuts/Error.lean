module
public import LogRank.TangentCuts.Scale

/-!
# Controlling both error terms of the low spectral estimate
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut.Frame
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open TangentStates (exponent rate)
open scoped Classical Matrix Kronecker ComplexOrder

variable (a : Frame)

lemma X_mono {n m : ℕ} (h : n ≤ m) : a.X^n ≤ a.X^m := pow_le_pow_right₀ a.X1 h

lemma X_boost {c : ℝ} (hc : c ≤ 1000) (n : ℕ) : c*a.X^n ≤ a.X^(n+1) := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (hc.trans a.X_big) (pow_nonneg a.X0.le _)

lemma error :
    a.c*(a.rows*a.P^2) + a.P^6*(2*a.k^(-(1/6:ℝ))) ≤
      a.δ^2 * ((a.P^2)^2*(1/a.X)) := by
  have hd := a.d0
  have hx := a.X0
  have hp := a.P0
  have h₁ : a.c*(a.rows*a.P^2) = a.P^4/a.X^5 := by
    unfold c rows
    field_simp
  have h₂ : a.P^6*(2*a.k^(-(1/6:ℝ))) ≤ a.P^4/a.X^5 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a.X_small
      (by norm_num : (0:ℝ) ≤ 2)) (pow_nonneg hp.le 6)).trans ?_
    have h : 2*a.P^2 ≤ a.X^95 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le a.PX _) (by norm_num)).trans
        ((a.X_boost (by norm_num) 2).trans (a.X_mono (by decide)))
    field_simp
    linarith only [h]
  rw [h₁,a.δ2]
  refine (add_le_add le_rfl h₂).trans ?_
  have hl : 2*a.P^2000 ≤ a.X^4 := by
    refine (mul_le_mul_of_nonneg_left (a.P_X (by decide)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    simpa using (a.X_boost (by norm_num : (2:ℝ) ≤ 1000) 1).trans (a.X_mono (by decide : 2 ≤ 4))
  rw [← two_mul]
  field_simp
  linarith only [hl]

lemma precision : a.P^2 * (8*(1/a.X)^2) ≤ a.δ^2/4 := by
  have hx := a.X0
  have hp := a.P0
  have hl : 32*a.P^2002 ≤ a.X^2 := by
    refine (mul_le_mul_of_nonneg_left (a.P_X (by decide)) (by norm_num : (0:ℝ) ≤ 32)).trans ?_
    simpa using a.X_boost (by norm_num : (32:ℝ) ≤ 1000) 1
  rw [a.δ2]
  field_simp
  linarith only [hl]

lemma front : 0 < a.c := by
  have hd := a.d0
  have hx := a.X0
  unfold c
  positivity

lemma row_nn : 0 ≤ a.rows := by
  have hd := a.d0
  unfold rows
  positivity

lemma row_eq : a.d^a.j*a.P^2 ≤ a.rows*a.d := by
  rw [rows,div_mul_cancel₀ _ a.d0.ne']

lemma bc : a.b = a.c*a.t := by
  have hd := a.d0
  have hx := a.X0
  unfold b c t
  field_simp

lemma b_nn : 0 ≤ a.b := by
  have hd := a.d0
  have hx := a.X0
  unfold b
  positivity

lemma t_nn : 0 ≤ a.t := by
  have hd := a.d0
  unfold t
  positivity

lemma one : a.j = 1 → a.P^2 ≤ a.c * a.q^25 := by
  intro hj
  have hd := a.d0
  have hx := a.X0
  have hp := a.P0
  rw [c,hj,pow_one]
  have h : a.P^2*a.X^5 ≤ a.q^25 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le a.PX _) (pow_nonneg hx.le _)).trans ?_
    rw [← pow_add]
    exact (a.X_mono (by decide : 2+5 ≤ 25)).trans (pow_le_pow_left₀ hx.le a.Xq _)
  field_simp
  linarith only [h]

lemma scale : a.d*a.t ≤ (a.X^10)^2 := by
  rw [t,mul_div_cancel₀ _ a.d0.ne',← pow_mul]
  exact a.X_mono (by decide)

lemma full : a.d*(a.P^2*a.t) ≤ (a.X^10)^2 := by
  rw [mul_left_comm,t,mul_div_cancel₀ _ a.d0.ne',← pow_mul]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.P0.le a.PX _) (pow_nonneg a.X0.le _)).trans ?_
  rw [← pow_add]
  exact a.X_mono (by decide)

end LogRank.TangentArity.Cut.Frame

