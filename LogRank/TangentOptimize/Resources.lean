module
public import LogRank.TangentOptimize.Margin

/-! Polynomial controls on the logarithms of the regularization and penalty scales. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


structure Resources (J : ℕ) (L s H R K D β α σ : ℝ) (n : ℕ) : Prop where
  tariff : Tariff J L s H R
  dim : 1 ≤ D
  precision : 0 < β
  precision' : β ≤ 1/100
  base : 2 ≤ K
  rate : 0.05 ≤ α
  rate' : α ≤ 0.2
  slack : 0 < σ
  slack' : σ ≤ 1/100
  room : optSize K D J L s β σ ^ threshold n ≤ log K

lemma number {N x : ℝ} (hn : 2 ≤ N) (ha : 0 ≤ x) (hb : x ≤ 10^6) :
    PowerLimit N 20 x :=
  ⟨hn,ha,hb.trans ((by norm_num : (10:ℝ)^6 ≤ 2^20).trans
    (pow_le_pow_left₀ (by norm_num) hn 20))⟩

lemma log_bound {N x : ℝ} {i : ℕ} (h : PowerLimit N i x) (hx : 1 ≤ x) :
    PowerLimit N i (log x) :=
  h.mono (log_nonneg hx) ((log_le_sub_one_of_pos (zero_lt_one.trans_le hx)).trans
    (sub_le_self _ zero_le_one))

namespace Resources
variable {J n : ℕ} {L s H R K D β α σ : ℝ}
  (p : Resources J L s H R K D β α σ n)
include p
local notation "N" => optSize K D J L s β σ
local notation "M" => magnitude J L s

lemma llK : 0 ≤ log (2+log K) :=
  log_nonneg (by linarith only [log_nonneg (by linarith only [p.base] : 1 ≤ K)])
lemma lL : 0 ≤ log L := log_nonneg p.tariff.norm
lemma ls : 0 ≤ log (1/s) :=
  log_nonneg ((one_le_div p.tariff.pos).mpr (by linarith only [p.tariff.score]))
lemma lb : 0 ≤ log (1/β) :=
  log_nonneg ((one_le_div p.precision).mpr (by linarith only [p.precision']))
lemma inv : 1 ≤ 1/σ := (one_le_div p.slack).mpr (by linarith only [p.slack'])

lemma pieces : 2 ≤ N ∧ D ≤ N ∧ J+1 ≤ N ∧ log L ≤ N ∧ log (1/s) ≤ N ∧
    log (1/β) ≤ N ∧ 1/σ ≤ N := by
  unfold optSize
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [p.llK,p.lL,p.ls,p.lb,p.inv,p.tariff.jp,p.dim]

lemma large : 2 ≤ N := p.pieces.1
lemma margin : Margin N K α σ n :=
  ⟨p.base,p.large,p.rate,p.rate',p.slack,p.slack',p.pieces.2.2.2.2.2.2,p.room⟩
lemma dlim : PowerLimit N 1 D := PowerLimit.basic p.large
  (zero_le_one.trans p.dim) p.pieces.2.1
lemma jlim : PowerLimit N 1 (J+1:ℝ) := PowerLimit.basic p.large
  (by positivity) p.pieces.2.2.1
lemma llim : PowerLimit N 1 (log L) := PowerLimit.basic p.large p.lL p.pieces.2.2.2.1
lemma slim : PowerLimit N 1 (log (1/s)) := PowerLimit.basic p.large p.ls p.pieces.2.2.2.2.1
lemma blim : PowerLimit N 1 (log (1/β)) := PowerLimit.basic p.large p.lb p.pieces.2.2.2.2.2.1
lemma two : PowerLimit N 1 2 := PowerLimit.basic p.large (by norm_num) p.large

lemma logmag : PowerLimit N 23 (log M) := by
  have hs := p.tariff.pos
  have hl := p.tariff.lp
  have h₀ := number p.large (by norm_num : (0:ℝ) ≤ 10^6) (by norm_num)
  rw [magnitude,div_eq_mul_one_div,log_mul (by positivity) (by positivity),
      log_mul (by positivity) hl.ne',log_mul (by norm_num) (by positivity)]
  exact (((log_bound h₀ (by norm_num)).add (log_bound p.jlim (by simp))).add p.llim).add p.slim

lemma logh : PowerLimit N 24 (log H) := by
  have he := log_le_log p.tariff.hp p.tariff.hlim.le
  rw [log_pow] at he
  push_cast at he
  exact (p.two.mul p.logmag).mono (log_nonneg p.tariff.h_one) he

lemma logr : PowerLimit N 25 (log R) := by
  rw [p.tariff.scope,log_mul p.tariff.magp.ne' p.tariff.hp.ne']
  exact p.logmag.add p.logh

end Resources

end LogRank.TangentOptimize
