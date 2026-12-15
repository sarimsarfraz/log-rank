module
public import LogRank.ScaleStep.Frame

/-! Size comparisons and the precision available at each of the two extractions. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleStep
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {b : Step} {s : Stage} {G X V F H U R B P S d e t z a x y u v : ℝ}
  {n m p q : ℕ}

namespace Frame
variable (h : Frame b G X V F H)
include h

lemma large : 1000 ≤ G := by linarith only [h.low,Nat.cast_nonneg (α := ℝ) b.p]
lemma gpos : 0 < G := by linarith only [h.large]
lemma xpos : 0 < X := by linarith only [h.large,h.amplification]
lemma product : 100*(V+100*X) ≤ F := by
  have hi : 100 ≤ 100*(slots b:ℝ)^2 := by nlinarith only [slots_real b]
  have hv := h.vnn
  have hx := h.xpos
  exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans h.raw

lemma fpos : 0 < F := by linarith only [h.product,h.xpos,h.vnn]
lemma fh : F ≤ H := by linarith only [h.threshold,h.fpos]
lemma xf : 10000*X ≤ F := by linarith only [h.product,h.vnn]
lemma xh : 10000*X ≤ H := h.xf.trans h.fh
lemma gh : G ≤ H := by linarith only [h.xh,h.amplification,h.large]
lemma sg : (slots b:ℝ) ≤ H := by
  have hm := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ b.n+10 by
    linarith only [Nat.cast_nonneg (α := ℝ) b.n]) (Nat.cast_nonneg (α := ℝ) (slots b))
  linarith only [hm,h.dimension,h.reserves.dim]
lemma ph : (b.p:ℝ) ≤ H := (size_p b).trans h.sg
lemma mh : (b.m:ℝ) ≤ H := (size_m b).trans h.ph

lemma weak_cost :
    128 + (F+(2*X+2))*b.s.ξ + b.s.C*(b.s.D+b.p+1+1)/b.s.ξ ≤ G := by
  have h₁ : F+(2*X+2) ≤ 2*F := by
    linarith only [h.xf,h.amplification,h.large]
  have h₂ : b.s.D+b.p+1+1 ≤ b.s.D+slots b+slots b+1 := by
    linarith only [size_p b,slots_real b]
  have h₃ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans b.s.hc)) b.s.hξ.le
  linarith only [h.loss,h₃,mul_le_mul_of_nonneg_right h₁ b.s.hξ.le]

lemma second_cost :
    100 + (F+G/2)*b.s.ξ + b.s.C*(b.s.D+slots b+slots b+1)/b.s.ξ ≤ G := by
  have h₁ : F+G/2 ≤ 2*F := by linarith only [h.xf,h.amplification,h.large]
  linarith only [h.loss,mul_le_mul_of_nonneg_right h₁ b.s.hξ.le]

lemma multiplier : Major b.s.M (G/1000) := (Major.exp_self _).mono h.main

lemma norm : Major b.M (G/500) :=
  (Major.two.mul h.multiplier).mono (by linarith only [h.large])

lemma first : Major b.B₀ (G/1000) :=
  h.top.smaller (zero_le_one.trans (first_value b)) (high_value b)

lemma raw_bound : 4 ≤ exp F := by linarith only [add_one_le_exp F,h.xf,h.amplification,h.large]


end Frame

end LogRank.ScaleStep
