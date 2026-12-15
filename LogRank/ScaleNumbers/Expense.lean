module
public import LogRank.ScaleNumbers.Fit

/-! Paying for a finite descent out of a gap between two likelihood budgets. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNumbers
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts

variable {K D B U V L P S R W M C ξ θ δ ε N r t z d e c b a u v x y : ℝ} {p q m n : ℕ}

open ScaleModel.Dictionary

namespace FitSize
variable (h : FitSize D L ε B)
include h

lemma expense_le (hk : 1 ≤ K) (hr : 0 ≤ r)
    (hc : c ≤ K^r + 6*B) (ha : 30*B ≤ log K * a) :
    expense D L ε c + 2 * log 2 ≤ K^(r+a) := by
  have hb := h.four
  have hk' := zero_lt_one.trans_le hk
  have hs := one_le_rpow hk hr
  have hl : 0 ≤ log K*r := mul_nonneg (log_nonneg hk) hr
  have h₁ : 2*log 2 ≤ (count D L ε:ℝ)*2 := by
    linarith only [count_ge D L ε,Major.two.log_le zero_lt_two]
  have h₂ : expense D L ε c + 2*log 2 ≤ (count D L ε:ℝ)*(K^r+(16*B+2)) := by
    have hh : c+log (D^2 / gain D L ε)+2 ≤ K^r+(16*B+2) := by
      linarith only [hc,h.log_ratio]
    unfold expense
    linarith only [h₁,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (count D L ε))]
  have h₃ : Major (16*B+2) (17*B) := Major.cheap (by linarith) (by linarith)
  refine h₂.trans ((h.count_bound.mul ((Major.scale hk' r).add h₃ hl (by linarith))).le_pow hk' ?_)
  linarith only [ha,hb]

lemma total (hk : 1 ≤ K) (hr : 0 ≤ r) (ha : 30*B ≤ log K*a) :
    expense D L ε (testCost D (K^r) L ε) + 2*log 2 ≤ K^(r+a) :=
  h.expense_le hk hr h.charge ha

lemma ordinary (hk : 1 ≤ K) (hr : 0 ≤ r) (ha : 30*B ≤ log K*a) :
    expense D L ε (K^r) ≤ K^(r+a) := by
  have hc : K^r ≤ K^r + 6*B := by linarith only [h.four]
  linarith only [h.expense_le hk hr hc ha,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

end FitSize

end LogRank.ScaleNumbers
