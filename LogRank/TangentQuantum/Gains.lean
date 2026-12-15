module
public import LogRank.TangentQuantum.TailBudget

/-! Numerical constants for the two growth regimes and the product estimates. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


namespace Budget
variable {K D e σ b T δ C : ℝ} {m n : ℕ} (p : Budget K D e σ b T δ m n)
include p
local notation "N" => size K D e m T δ
local notation "R" => testSize K D e m T δ
local notation "Q" => (N + 1/σ)


lemma Mpos : 0 < (m:ℝ)^(1.55:ℝ) := Real.rpow_pos_of_pos p.mp _

lemma Msqrt : √((m:ℝ)^(1.55:ℝ)) = (m:ℝ)^(0.775:ℝ) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul p.mp.le]
  norm_num

lemma Mdiv : √((m:ℝ)^(1.55:ℝ))/m = (m:ℝ)^(-0.225:ℝ) := by
  rw [p.Msqrt,← Real.rpow_sub_one p.mp.ne']
  norm_num

omit p in
lemma gain_pos : 0 < gain C D e := by
  unfold gain multiplier
  positivity

lemma growth_low (hc : 1 ≤ C) : 8000 ≤ growth (2*C) D e := by
  have hd := p.dp
  have he := p.rate
  unfold growth
  have hh : 1 ≤ exp ((2*C)*(D+1)/e) := Real.one_le_exp_iff.mpr (by positivity)
  linarith

lemma gain_le (hc : 1 ≤ C) : 2000*gain C D e ≤ growth (2*C) D e := by
  unfold growth gain multiplier
  rw [← mul_assoc]
  exact mul_le_mul (by norm_num) (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by linarith) p.rate.le)) (Real.exp_pos _).le (by norm_num)

lemma dual_price (hc : 1 ≤ C) {c : ℝ} (hc' : c ≤ K^D) :
    2000*gain C D e*b/√(m:ℝ) + 1000*R*b^2*(1+√c)*√(exceptional K e) ≤
      error (2*C) D e b m δ := by
  apply add_le_add _ ((p.rare_loss hc').trans (half_le_self p.pos.le))
  rw [div_eq_mul_inv,Real.sqrt_eq_rpow,← Real.rpow_neg p.mp.le]
  have hb := p.oneB
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le p.m1 (by norm_num))
    (Real.rpow_nonneg p.mp.le _) ?_
  · exact mul_le_mul (p.gain_le hc) (le_self_pow₀ hb (by decide))
      (zero_le_one.trans hb) (le_trans (by norm_num) (p.growth_low hc))
  · exact mul_nonneg (le_trans (by norm_num) (p.growth_low hc)) (sq_nonneg b)

lemma product_price (hc : 1 ≤ C) :
    8000*b^2*(√((m:ℝ)^(1.55:ℝ))/m) + δ ≤ error (2*C) D e b m δ := by
  rw [p.Mdiv]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (p.growth_low hc) (sq_nonneg b)) (Real.rpow_nonneg p.mp.le _))
    le_rfl

lemma relative_price (hc : 1 ≤ C) {x : ℝ} (hx : 0 ≤ x) :
    1000*gain C D e*x + 1000*R*b^2*√(exceptional K e) + δ/2 ≤ growth (2*C) D e*x + δ := by
  have hp := gain_pos (C := C) (D := D) (e := e)
  have hg : 1000*gain C D e ≤ growth (2*C) D e := by linarith only [p.gain_le hc,hp]
  linarith only [mul_le_mul_of_nonneg_right hg hx,p.rare_small]

end Budget

end LogRank.TangentQuantum
