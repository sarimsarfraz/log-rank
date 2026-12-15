module
public import LogRank.TangentOptimize.Resources
public import LogRank.TangentOptimize.Column

/-! Accuracy, program size and dimension for a family of transported tests. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def programCost (M δ : ℝ) := 4*M/δ

structure Batch (K D M δ α σ : ℝ) (n : ℕ) : Prop where
  base : 2 ≤ K
  dim : 1 ≤ D
  bound : 2 ≤ M
  positive : 0 < δ
  accuracy : δ ≤ 1
  rate : 0.05 ≤ α
  rate' : α ≤ 0.2
  slack : 0 < σ
  slack' : σ ≤ 1/100
  room : (prepSize K D M δ + 1/σ)^threshold n ≤ log K

namespace Batch
variable {n : ℕ} {K D M δ α σ : ℝ} (p : Batch K D M δ α σ n)
include p
local notation "N" => prepSize K D M δ
local notation "P" => programCost M δ

lemma kp : 0 < K := by linarith only [p.base]
lemma k1 : 1 ≤ K := by linarith only [p.base]
lemma ap : 0 < α := by linarith only [p.rate]
lemma mp : 0 < M := by linarith only [p.bound]
lemma m1 : 1 ≤ M := by linarith only [p.bound]
lemma dim5 : 1 ≤ 5*D := by linarith only [p.dim]

lemma llK : 0 ≤ log (2+log K) :=
  log_nonneg (by linarith only [log_nonneg p.k1])

lemma twoM : 2*M ≤ 2*M/δ :=
  le_div_self (by have := p.mp; positivity) p.positive p.accuracy

lemma ratio : 1 ≤ 2*M/δ := by linarith only [p.bound,p.twoM]
lemma lM : 0 ≤ log (2*M/δ) := log_nonneg p.ratio

lemma pieces : 2 ≤ N ∧ D ≤ N ∧ log (2+log K) ≤ N ∧ log (2*M/δ) ≤ N := by
  unfold prepSize
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [p.dim,p.llK,p.lM]

lemma large : 2 ≤ N := p.pieces.1

lemma extra : N ≤ N+1/σ := le_add_of_nonneg_right (by have := p.slack; positivity)

lemma margin : Margin (N+1/σ) K α σ n :=
  ⟨p.base,p.large.trans p.extra,p.rate,p.rate',p.slack,p.slack',
   le_add_of_nonneg_left (by linarith only [p.large]),p.room⟩

lemma largeP : 4*M ≤ P :=
  le_div_self (by have := p.mp; positivity) p.positive p.accuracy

lemma p1 : 1 ≤ P := by linarith only [p.bound,p.largeP]
lemma pp : 0 < P := zero_lt_one.trans_le p.p1

lemma copies : 1 ≤ ⌈P⌉₊ := Nat.one_le_cast.mp (p.p1.trans (Nat.le_ceil _))

lemma upper : (⌈P⌉₊:ℝ) ≤ 2*P :=
  (Nat.ceil_lt_add_one p.pp.le).le.trans (by linarith only [p.p1])

lemma dlim : PowerLimit N 1 D := PowerLimit.basic p.large
  (zero_le_one.trans p.dim) p.pieces.2.1
lemma llim : PowerLimit N 1 (log (2+log K)) := PowerLimit.basic p.large p.llK p.pieces.2.2.1
lemma ratioLimit : PowerLimit N 1 (log (2*M/δ)) :=
  PowerLimit.basic p.large p.lM p.pieces.2.2.2
lemma two : PowerLimit N 1 2 := PowerLimit.basic p.large (by norm_num) p.large
lemma log2 : PowerLimit N 1 (log 2) := log_bound p.two (by norm_num)
lemma logM : PowerLimit N 1 (log M) := p.ratioLimit.mono (log_nonneg p.m1)
  (log_le_log p.mp (by linarith only [p.twoM,p.mp]))
lemma logP : PowerLimit N 2 (log P) := by
  rw [show P = 2*(2*M/δ) by unfold programCost; ring,log_mul (by norm_num)
    (zero_lt_one.trans_le p.ratio).ne']
  exact p.log2.add p.ratioLimit

lemma logCopies : PowerLimit N 3 (log ⌈P⌉₊) := by
  have h : (1:ℝ) ≤ ⌈P⌉₊ := Nat.one_le_cast.mpr p.copies
  have he := log_le_log (zero_lt_one.trans_le h) p.upper
  rw [log_mul (by norm_num) p.pp.ne'] at he
  exact (p.log2.add p.logP).mono (log_nonneg h) he

lemma mass (hI : (Fintype.card X : ℝ) ≤ M) :
    (Fintype.card X : ℝ)*(P⁻¹)^2 ≤ (δ/2)^2/2 := by
  refine (mul_le_mul_of_nonneg_right hI (sq_nonneg _)).trans ?_
  have hδ := p.positive
  have hm := p.mp
  unfold programCost
  field_simp
  linarith only [p.bound]

end Batch

end LogRank.TangentOptimize
