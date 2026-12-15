module
public import LogRank.TangentOptimize.Objective
public import LogRank.ScaleModel.PowerLimit

/-! Explicit scales and minimum penalty for the grouped optimization. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def magnitude (J : ℕ) (L s : ℝ) := 10^6*((J:ℝ)+1)*L/s

def radius (J : ℕ) (L H s : ℝ) := s/(1000*((J:ℝ)+1)*L*H)

def debit (J : ℕ) (s : ℝ) := s/(20*((J:ℝ)+1))

structure Tariff (J : ℕ) (L s H R : ℝ) : Prop where
  count : 2 ≤ J
  norm : 1 ≤ L
  pos : 0 < s
  score : s ≤ 1/4
  weight : H*s = 10^6*((J:ℝ)+1)*log (magnitude J L s)
  scope : R = magnitude J L s * H

lemma tariff {J : ℕ} {L s : ℝ} (hj : 2 ≤ J) (hl : 1 ≤ L) (hs : 0 < s) (hs' : s ≤ 1/4) :
    Tariff J L s (penalty J L s) (rangeCost J L s) := by
  refine ⟨hj,hl,hs,hs',?_,?_⟩
  · rw [penalty,div_mul_cancel₀ _ hs.ne']
    rfl
  · rw [rangeCost,magnitude]
    ring

namespace Tariff
variable {J : ℕ} {L s H R : ℝ} (p : Tariff J L s H R)
include p
local notation "M" => magnitude J L s

lemma jp : (2:ℝ) ≤ J := by exact_mod_cast p.count

lemma lp : 0 < L := zero_lt_one.trans_le p.norm

lemma mag_large : 10^6*((J:ℝ)+1)*L ≤ M := by
  have hl := p.lp
  exact le_div_self (by positivity) p.pos (by linarith only [p.score])

lemma mag : 10^6*((J:ℝ)+1) ≤ M :=
  (le_mul_of_one_le_right (by positivity) p.norm).trans p.mag_large

lemma mag2 : 4 ≤ M := by linarith only [p.jp,p.mag]

lemma mag1 : 1 ≤ M := by linarith only [p.mag2]

lemma magp : 0 < M := zero_lt_one.trans_le p.mag1

lemma log1 : 1 ≤ log M := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  refine le_trans ?_ (log_le_log (by norm_num) p.mag2)
  rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith

lemma weight_low : 10^6*((J:ℝ)+1) ≤ H*s := by
  rw [p.weight]
  exact le_mul_of_one_le_right (by positivity) p.log1

lemma h_low : 10^6*((J:ℝ)+1) ≤ H :=
  (le_div_self (by positivity) p.pos (by linarith only [p.score])).trans
    ((div_le_iff₀ p.pos).mpr p.weight_low)

lemma h_large : 100 ≤ H := by linarith only [p.h_low,p.jp]

lemma h_one : 1 ≤ H := by linarith only [p.h_large]

lemma hp : 0 < H := zero_lt_one.trans_le p.h_one

lemma hj : (2:ℝ)*J ≤ H := by linarith only [p.h_low,p.jp]

lemma hr : H ≤ R := by
  rw [p.scope]
  exact le_mul_of_one_le_left p.hp.le p.mag1

lemma r_large : 100 ≤ R := p.h_large.trans p.hr

lemma rp : 0 < R := p.hp.trans_le p.hr

lemma jr : J*(L*H) ≤ R := by
  rw [p.scope,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (by linarith only [p.jp]) p.lp.le).trans p.mag_large) p.hp.le

lemma ar {l : ℝ} (h : l ≤ L) : J*l ≤ R :=
  (mul_le_mul_of_nonneg_left (h.trans (le_mul_of_one_le_right p.lp.le p.h_one))
    (Nat.cast_nonneg _)).trans p.jr

lemma logh : log M ≤ H := by
  apply le_of_mul_le_mul_right _ p.pos
  rw [p.weight,mul_comm (log _)]
  exact mul_le_mul_of_nonneg_right (by linarith only [p.jp,p.score]) (by linarith only [p.log1])

lemma hlim : PowerLimit M 2 H := by
  refine ⟨by linarith only [p.mag2],p.hp.le,?_⟩
  rw [sq]
  have hh : H ≤ M * log M := by
    unfold magnitude
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ p.pos).mpr
    rw [p.weight]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) p.norm)
      (by linarith only [p.log1])
  exact hh.trans (mul_le_mul_of_nonneg_left
    (by linarith only [log_le_sub_one_of_pos p.magp]) p.magp.le)

lemma rlim : PowerLimit M 3 R := by
  rw [p.scope]
  exact (PowerLimit.self p.hlim.base).mul p.hlim

lemma rad_pos {l : ℝ} (hl : 1 ≤ l) : 0 < radius J l H s := by
  have := p.hp
  have := p.pos
  unfold radius
  positivity

lemma rad_low {l : ℝ} (hl : 1 ≤ l) (hl' : l ≤ L) : (radius J l H s)⁻¹ ≤ R := by
  have hs := p.pos
  have hh := p.hp
  rw [radius,inv_div,p.scope,magnitude,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hs.le
  gcongr
  norm_num

lemma debit_pos : 0 < debit J s := div_pos p.pos (by positivity)

lemma debit_small : debit J s ≤ s := div_le_self p.pos.le (by linarith only [p.jp])

end Tariff

end LogRank.TangentOptimize
