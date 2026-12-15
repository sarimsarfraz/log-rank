module
public import LogRank.TangentOptimize.Batch

/-! One logarithmic size bound for the entire list and all programmed rotations. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


namespace Batch
variable {n : ℕ} {K D M δ α σ : ℝ} (p : Batch K D M δ α σ n)
include p
local notation "N" => prepSize K D M δ
local notation "P" => programCost M δ

lemma logCount {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 3*M) :
    PowerLimit (N+1/σ) 30 (log (2+c)) := by
  have he := log_le_log (by positivity : 0 < 2+c)
    (show 2+c ≤ P by linarith only [hu,p.bound,p.largeP])
  exact ((p.logP.mono (log_nonneg (by linarith only [hc])) he).inc (by decide)).of_base p.extra

lemma logDim : PowerLimit (N+1/σ) 30 (log (2*(2*P))) := by
  have hp := p.pp
  rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) hp.ne']
  exact ((p.log2.add (p.log2.add p.logP)).inc (by decide)).of_base p.extra

lemma logCombined :
    PowerLimit N 6 (log (2*(⌈P⌉₊:ℝ)*M/P⁻¹)) := by
  have hp := p.pp
  have hm := p.mp
  have hc : 0 < (⌈P⌉₊:ℝ) := Nat.cast_pos.mpr p.copies
  rw [div_inv_eq_mul,log_mul (by positivity) hp.ne',log_mul (by positivity) hm.ne',
    log_mul (by norm_num) hc.ne']
  exact ((p.log2.add p.logCopies).add p.logM).add p.logP

lemma size_limit : PowerLimit N 25 (size K (5*D) α ⌈P⌉₊ M P⁻¹) := by
  have h₅ := number p.large (by norm_num : (0:ℝ)≤5) (by norm_num)
  have ha : PowerLimit N 20 (1/α) := number p.large (by have := p.ap; positivity)
    ((div_le_iff₀ p.ap).mpr (by linarith only [p.rate]))
  exact (((p.two.add (h₅.mul p.dlim)).add ha).add p.logCombined).add p.llim

lemma thresh : size K (5*D) α ⌈P⌉₊ M P⁻¹ ^ 256 ≤ N^threshold n :=
  ((p.size_limit.pow 256).inc (by change 6400 ≤ 10000*(n+1); omega)).le

lemma allowed : size K (5*D) α ⌈P⌉₊ M P⁻¹ ^ 256 ≤ log K :=
  p.thresh.trans ((pow_le_pow_left₀ (by linarith only [p.large]) p.extra _).trans p.room)

lemma price : exp (size K (5*D) α ⌈P⌉₊ M P⁻¹ ^ 256) ≤ testBound K D M δ (threshold n) :=
  Real.exp_le_exp.mpr p.thresh

lemma program_dim : K^P ≤ K^(5*D*(⌈P⌉₊:ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le p.k1 ((Nat.le_ceil _).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) p.dim5))

end Batch

end LogRank.TangentOptimize
