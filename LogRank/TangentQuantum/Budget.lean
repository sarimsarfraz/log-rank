module
public import LogRank.TangentQuantum.Size
public import LogRank.TangentQuantum.CoherentAction

/-! Parameter budget for the tangent and both kinds of compressed test. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def level (n : ℕ) := 512 * (n+1)

lemma level_large (n : ℕ) : 256 ≤ level n := by unfold level; omega

def testSize (K D e m T δ : ℝ) := exp (size K D e m T δ ^ 220)

def gain (C D e : ℝ) := 2 * multiplier C (2*D) e

def exceptional (K e : ℝ) := exp (-(K^(e/2)))

def tolerance (m b δ : ℝ) := δ/(2*circuitCost (m^(1.55:ℝ)) b)

namespace Setting
variable {K D e b T δ : ℝ} {m : ℕ} (p : Setting K D e m T δ)
include p

local notation "N" => size K D e m T δ
local notation "R" => testSize K D e m T δ

lemma internal : Setting K D e m 1 δ := {p with norm := le_rfl}

lemma internal_le : size K D e m 1 δ ≤ N := by
  rw [p.internal.amount,p.amount,Real.log_one]
  linarith only [p.lT]

lemma rad_internal : testSize K D e m 1 δ ≤ R := by
  unfold testSize
  exact Real.exp_le_exp.mpr (pow_le_pow_left₀ (zero_le_one.trans p.internal.one) p.internal_le _)

lemma rad_rank {L : ℕ} (hL : 220 ≤ L) : testSize K D e m 1 δ ≤ rankCost K D e m δ L :=
  Real.exp_le_exp.mpr (pow_le_pow_right₀ p.internal.one hL)

lemma rad_four : 4 ≤ R := by
  have h := p.four.trans (le_self_pow₀ p.one (by decide : (220:ℕ) ≠ 0))
  exact (by linarith : 4 ≤ N^220 + 1).trans (Real.add_one_le_exp _)

lemma rad_norm : T ≤ R := by
  rw [testSize, ← Real.log_le_iff_le_exp p.tp]
  exact (p.TBound.inc (by decide : 1 ≤ 220)).le

lemma rad_bound : PowerLimit N 220 (log R) := by
  rw [testSize,Real.log_exp]
  exact ⟨p.two,pow_nonneg (zero_le_one.trans p.one) _,le_rfl⟩

lemma c₁ (hb : 1 ≤ b) : 1 ≤ circuitCost ((m:ℝ)^(1.55:ℝ)) b :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_rpow p.m1 (by norm_num))) (one_le_pow₀ hb)

lemma tol_pos (hb : 1 ≤ b) : 0 < tolerance m b δ :=
  div_pos p.pos (mul_pos (by norm_num) (zero_lt_one.trans_le (p.c₁ hb)))

lemma tol_le (hb : 1 ≤ b) : tolerance m b δ ≤ 1 :=
  div_le_one_of_le₀ (p.acc.trans (by linarith only [p.c₁ hb]))
    (by linarith only [p.c₁ hb])

lemma tol_eq (hb : 1 ≤ b) : circuitCost ((m:ℝ)^(1.55:ℝ)) b * tolerance m b δ = δ/2 := by
  have hh := (zero_lt_one.trans_le (p.c₁ hb)).ne'
  unfold tolerance
  field_simp

lemma logbBound (hb : 1 ≤ b) (hbm : b ≤ m) : PowerLimit N 1 (log b) :=
  p.mBound.mono (Real.log_nonneg hb) (Real.log_le_log (zero_lt_one.trans_le hb) hbm)

lemma logNum {x : ℝ} (hx : 1 ≤ x) (hy : x ≤ 10^6) : PowerLimit N 10 (log x) :=
  (p.num (zero_le_one.trans hx) hy).mono (Real.log_nonneg hx)
    (le_trans (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)) (by linarith))

lemma tol_bound (hb : 1 ≤ b) (hbm : b ≤ m) : -log (tolerance m b δ) ≤ N^40 := by
  have hp := zero_lt_one.trans_le hb
  have hm := p.mp
  have he : -log (tolerance m b δ) = (-log δ) +
      (log 2 + ((log 1000 + (1.55:ℝ)*log m) + 4*log b)) := by
    rw [tolerance,circuitCost,Real.log_div p.pos.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_rpow hm,Real.log_pow]
    push_cast
    ring
  rw [he]
  have ha := p.logNum (by norm_num : (1:ℝ) ≤ 1000) (by norm_num)
  have hc := p.num (by norm_num : (0:ℝ) ≤ 1.55) (by norm_num)
  have hd := p.num (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  exact ((p.δBound.add (p.log2Bound.add ((ha.add (hc.mul p.mBound)).add
    (hd.mul (p.logbBound hb hbm))))).inc (by decide)).le

end Setting

structure Budget (K D e σ b T δ : ℝ) (m n : ℕ) : Prop extends Setting K D e m T δ where
  sig : 0 < σ
  oneB : 1 ≤ b
  nameSize : b^1000 ≤ (m : ℝ)
  copiesLarge : 1000 ≤ log m
  threshold : (size K D e m T δ + 1/σ) ^ level n ≤ log K

end LogRank.TangentQuantum
