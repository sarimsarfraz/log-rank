module
public import LogRank.ScaleNumbers.Major

/-! A common finite budget for both greedy fits. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNumbers
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts

variable {K D B U V L P S R W M C ξ θ δ ε N r t z d e c b a u v x y : ℝ} {p q m n : ℕ}

open ScaleModel.Dictionary

/-- Upper bounds needed for counting approximants. The inverse accuracy
enters on the same logarithmic scale as the two norm bounds. -/
structure FitSize (D L ε B : ℝ) : Prop where
  four : 4 ≤ B
  hD : 1 ≤ D
  hL : 2 ≤ L
  he : 0 < ε
  costD : Major D B
  costL : Major L B
  costE : Major ε⁻¹ B

namespace FitSize
variable (h : FitSize D L ε B)
include h

lemma ratio : Major (D^2 / gain D L ε) (10*B) := by
  have hd := zero_lt_one.trans_le h.hD
  have he := h.he
  have hb : 1 ≤ B := by linarith only [h.four]
  have hs := (h.costL.mul h.costD).add_same ((Major.two.mono hb).mul h.costD)
  have hx := hs.pow 2
  have hy := (Major.one.mono (show 0 ≤ (2:ℕ)*(B+B+1) by norm_num; linarith)).add_same hx
  rw [show D^2 / gain D L ε = D^2 * 2 * (1+(L*D+2*D)^2) * ε⁻¹ * ε⁻¹ by
      unfold gain fraction
      have : 0 < 1+(L*D+2*D)^2 := by positivity
      field_simp]
  refine (((((h.costD.pow 2).mul Major.two).mul hy).mul h.costE).mul h.costE).mono ?_
  push_cast
  linarith only [h.four]

lemma count_bound : Major (count D L ε:ℝ) (11*B) := by
  have he := h.he
  have hv : 0 ≤ D^2 / gain D L ε := h.ratio.nn
  have ht : (count D L ε:ℝ) ≤ D^2 / gain D L ε + 2 := by
    simp only [count,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one hv]
  have h₁ := h.ratio.add_same (Major.two.mono (by linarith only [h.four]))
  exact (h₁.smaller (by positivity) ht).mono (by linarith only [h.four])

lemma charge : testCost D c L ε ≤ c + 6*B := by
  have hd := zero_lt_one.trans_le h.hD
  have hl : 0 < L := by linarith only [h.hL]
  have he := h.he
  have hh := ((h.costL.mul h.costD).mul h.costD).mul h.costE
  have hg : L*D/(2*(ε/D)) ≤ L*D*D*ε⁻¹ := by
    field_simp
    linarith
  have hs := hh.smaller (by positivity) hg
  unfold testCost
  linarith only [Major.two.log_le zero_lt_two,hs.log_le (by positivity),h.four]

lemma log_ratio : log (D^2 / gain D L ε) ≤ 10*B := by
  apply h.ratio.log_le
  have hd := zero_lt_one.trans_le h.hD
  have he := h.he
  unfold gain fraction
  positivity

end FitSize

end LogRank.ScaleNumbers
