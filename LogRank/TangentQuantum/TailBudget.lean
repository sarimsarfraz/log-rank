module
public import LogRank.TangentQuantum.Threshold

/-! Absorbing the exceptional labels uniformly in the physical dimensions. -/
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


lemma rare_rate : 2*(1+D)*(2+log K) ≤ K^(e/2) := by
  have hd := p.dp
  have hk := p.kp
  have hl := p.lK
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow hk]
  have h₂ := p.num (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hc := (h₂.mul ((p.log2Bound.add p.Dbound).add p.llBound)).mul p.eBound
  have ht := hc.end_le (le_trans (by decide) (level_large n)) p.low
  rw [← mul_div_assoc,mul_one,div_le_iff₀ p.rate] at ht
  linarith only [ht, Real.log_le_sub_one_of_pos (by positivity : 0 < 1+D)]

lemma rare_card {c : ℝ} (hc : c ≤ K^D) :
    log (1+√c) ≤ log 2 + D*log K := by
  have hk := p.kp
  have h1 := Real.one_le_rpow (by linarith only [p.base] : 1 ≤ K) p.dp.le
  have h₂ : √c ≤ K^D :=
    Real.sqrt_le_iff.mpr ⟨by positivity,hc.trans (le_self_pow₀ h1 (by decide))⟩
  rw [← Real.log_rpow hk, ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by linarith)

lemma rare_price :
    log 1000 + log R + 2*log b + log 2 + (-log δ) + log 2 ≤ log K := by
  have h₁ := p.logNum (by norm_num : (1:ℝ) ≤ 1000) (by norm_num)
  have h₂ := p.num (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h₃ := p.logbBound p.oneB p.b_le
  have h := (((((h₁.add p.rad_bound).add (h₂.mul h₃)).add p.log2Bound).add
    p.δBound).add p.log2Bound)
  exact h.end_le (le_trans (by decide) (level_large n)) p.low

lemma rare_loss {c : ℝ} (hc : c ≤ K^D) :
    1000*R*b^2*(1+√c)*√(exceptional K e) ≤ δ/2 := by
  have hp : 0 < R := by linarith only [p.rad_four]
  have hb : 0 < b := zero_lt_one.trans_le p.oneB
  have hd := p.pos
  rw [exceptional, ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_sqrt (by positivity),Real.log_exp,Real.log_div hd.ne' (by positivity)]
  push_cast
  linarith only [p.rare_card hc,p.rare_price,p.rare_rate,p.dim]

lemma rare_small : 1000*R*b^2*√(exceptional K e) ≤ δ/2 := by
  have hk := p.kp
  simpa only [Real.sqrt_zero,add_zero,mul_one] using
    p.rare_loss (show (0:ℝ) ≤ K^D from by positivity)

end Budget

end LogRank.TangentQuantum
