module
public import LogRank.TangentQuantum.Budget

/-! Applying the logarithmic threshold to the trace error and pencil tests. -/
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


lemma b_le : b ≤ m := (le_self_pow₀ p.oneB (by decide : (1000:ℕ) ≠ 0)).trans p.nameSize

lemma enlarged : N ≤ Q := le_add_of_nonneg_right (div_nonneg zero_le_one p.sig.le)

lemma low : N ^ level n ≤ log K :=
  (pow_le_pow_left₀ (zero_le_one.trans p.one) p.enlarged _).trans p.threshold

lemma internal_threshold : size K D e m 1 δ ^ 256 ≤ log K :=
  ((pow_le_pow_left₀ (zero_le_one.trans p.internal.one) p.internal_le _).trans
    (pow_le_pow_right₀ p.one (level_large n))).trans p.low

lemma sigBound : PowerLimit Q 1 (1/σ) :=
  PowerLimit.basic (p.two.trans p.enlarged) (div_nonneg zero_le_one p.sig.le)
    (le_add_of_nonneg_left (zero_le_one.trans p.one))

lemma sig_log : 2 * log R ≤ σ * log K := by
  have h := ((p.num (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul p.rad_bound).of_base p.enlarged
  have hl := (h.mul p.sigBound).end_le (le_trans (by decide) (level_large n)) p.threshold
  rw [← mul_div_assoc,mul_one,div_le_iff₀ p.sig,mul_comm (log K)] at hl
  exact hl

lemma trace_budget : R^2 * K^(-σ) ≤ 1 := by
  have hp : 0 < R := by linarith only [p.rad_four]
  have hk := p.kp
  apply (Real.log_le_log_iff (by positivity) zero_lt_one).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_rpow hk,
    Real.log_one]
  push_cast
  linarith only [p.sig_log]

lemma rate_log : 2 * log R ≤ e * log K := by
  have h := ((p.num (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul p.rad_bound).mul p.eBound
  have hl := h.end_le (le_trans (by decide) (level_large n)) p.low
  rw [← mul_div_assoc,mul_one,div_le_iff₀ p.rate,mul_comm (log K)] at hl
  exact hl

lemma rank_lt : R < K^e := by
  have hp : 1 < R := by linarith only [p.rad_four]
  have hk := p.kp
  rw [← Real.log_lt_log_iff (zero_lt_one.trans hp) (by positivity),Real.log_rpow hk]
  linarith only [p.rate_log,Real.log_pos hp]

lemma pencil_size : (2 + 2*D + 1/e + log (2*R))^n ≤ log K := by
  have hp : 0 < R := by linarith only [p.rad_four]
  rw [Real.log_mul (by norm_num) hp.ne']
  have h₂ := p.num (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h := (((h₂.add (h₂.mul p.Dbound)).add p.eBound).add
    (p.log2Bound.add p.rad_bound)).pow n
  exact h.end_le (by unfold level; simp; omega) p.low

lemma log_bound : N^225 ≤ log K :=
  (pow_le_pow_right₀ p.one (le_trans (by decide) (level_large n))).trans p.low

end Budget

end LogRank.TangentQuantum
