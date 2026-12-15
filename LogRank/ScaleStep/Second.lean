module
public import LogRank.ScaleStep.Reduce

/-! Charging both slope changes to a single factor 1 + 3/n per step. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleStep
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {b : Step} {s : Stage} {G X V F H U R B P S d e t z a x y u v : ℝ}
  {n m p q : ℕ}

lemma raise_square (hn : 1 ≤ n) : (raise n)^2 ≤ 1+3/(n:ℝ) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh := one_div_le_one_div_of_le zero_lt_one hn'
  have hx : 0 ≤ 1/(n:ℝ) := by positivity
  have he : 1/(n:ℝ) ≤ 1 := by simpa using hh
  rw [raise,show 3/(n:ℝ) = 3*(1/n) by ring]
  nlinarith only [hx,he]

lemma raise_square_two (hn : 3 ≤ n) : (raise n)^2 ≤ 2 := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have he : (3:ℝ)/n ≤ 1 := (div_le_one (by linarith : 0 < (n:ℝ))).mpr hn'
  linarith only [he,raise_square (show 1 ≤ n by omega)]

namespace Frame
variable (h : Frame b G X V F H)
include h

lemma slope_charge :
    2+(6*X+midSlope b.n V X+1)*raise b.n ≤ V*(1+3/b.n)+100*X := by
  have hn : 3 ≤ b.n := by have := b.hn; omega
  have hn' : 1 ≤ b.n := by omega
  have h₁ := mul_le_mul_of_nonneg_left (raise_square hn') h.vnn
  have h₂ := mul_le_mul_of_nonneg_left (raise_square_two hn) h.xpos.le
  have h₃ := mul_le_mul_of_nonneg_left (slope_two b.n hn') h.xpos.le
  unfold midSlope
  linarith only [h₁,h₂,h₃,slope_two b.n hn',h.amplification,h.large]

theorem second_compression (g : Next b G X V) :
    Compress (b.p+b.q) b.p (2*h.work.d₂) b.z (2*h.work.P₂)
      (h.work.S₂*2) b.finish.S h.work.τ (b.s.K^(4*base)) := by
  have ha := h.amplification
  have hl := h.large
  have hd : 1 ≤ 2*h.work.d₂ := by linarith only [h.d₂]
  have hw : Scaled (2*h.work.d₂) (40*X) b.d :=
    ((Scaled.exact_mul (26*X) (zero_le_one.trans (d_bound b))).left Major.two).mono (by linarith)
  have hc : Major (2*h.work.P₂) X :=
    (Major.two.mul ((Major.exp_self (40*G)).mul h.coeff)).mono (by linarith)
  have hm := h.vnn.trans h.slope_base
  have hu : Major (h.work.S₂*2) (6*X+midSlope b.n V X+1) :=
    ((Major.exp_self (6*X)).mul (Major.exp_self _)).mul Major.two
  have hr := (exp_le_exp.mpr h.slope_charge).trans g.slope
  intro Y Z _ _ μ f e hz hf
  exact h.reduce hd hw (by linarith only [h.P₂]) hc (by linarith only [h.S₂]) hu
    (by linarith only [hm,h.xpos]) (by linarith only [h.mid_le,h.vnn,ha,hl]) hr hz hf

end Frame

end LogRank.ScaleStep
