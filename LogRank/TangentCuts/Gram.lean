module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import LogRank.TangentCuts.Error

/-!
# A moment order for the Gram estimate
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut.Frame
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open TangentStates (exponent rate)
open scoped Classical Matrix Kronecker ComplexOrder

variable (a : Frame)

lemma w_low : a.S^3 ≤ (a.w:ℝ) := Nat.le_ceil _

lemma w_pos : 1 ≤ a.w :=
  by exact_mod_cast ((one_le_pow₀ a.S1).trans a.w_low)

lemma w_high : (a.w:ℝ) ≤ 2*a.X^3 := by
  refine (Nat.ceil_lt_add_one (pow_nonneg a.S0.le 3)).le.trans ?_
  linarith only [pow_le_pow_left₀ a.S0.le a.SX 3,one_le_pow₀ (n:=3) a.X1]

lemma w_dim : a.d^a.m + a.d^a.m ≤ 4^a.w := by
  have hd := a.d0
  have hs := a.S0
  have h₁ : 1 ≤ log (4:ℝ) := by
    rw [le_log_iff_exp_le (by norm_num)]
    linarith only [exp_one_lt_three]
  have h₂ : (a.m:ℝ) * log a.d ≤ a.S^2 := by
    rw [sq]
    exact mul_le_mul (by linarith only [a.hm']) a.hd' (log_nonneg a.hd) hs.le
  have h₃ : 2 + a.S^2 ≤ a.S^3 := by
    rw [pow_succ' a.S 2]
    linarith only [mul_le_mul_of_nonneg_right a.hS (sq_nonneg a.S),one_le_pow₀ (n:=2) a.S1]
  rw [← two_mul,← log_le_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,log_pow]
  exact ((add_le_add (log_le_self (by norm_num)) h₂).trans h₃).trans
    (a.w_low.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h₁))

lemma w_error : 128*(a.w:ℝ)*((a.X^10)^2)^2*a.k^(-(1/6:ℝ)) < a.δ^4 := by
  have hx := a.X0
  have hk := a.k0
  refine lt_of_lt_of_le ?_ a.δ4_low
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a.w_high (by norm_num : (0:ℝ) ≤ 128))
    (by positivity : 0 ≤ ((a.X^10)^2)^2)) a.X_small (by positivity) (by positivity)) ?_
  have h : (256:ℝ) < a.X^56 := by
    exact lt_of_lt_of_le (by linarith only [a.X_big] : (256:ℝ) < a.X)
      (le_self_pow₀ a.X1 (by decide))
  field_simp
  linarith only [h]

lemma gram {I : Type} [Fintype I] (hi : (Fintype.card I:ℝ) = a.d) :
    GramParams (Fin a.m → I) a.k (a.X^10) a.δ a.w := by
  refine ⟨a.hk,a.large,pow_pos a.X0 _,a.w_pos,?_,a.w_error⟩
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,hi]
  exact a.w_dim

end LogRank.TangentArity.Cut.Frame

