module
public import LogRank.ScaleStep.Mixture

/-! Uniform allowances for the carried terms and the next lower grade. -/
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

lemma dim₁ : b.d+h.work.d₀+1 ≤ h.work.d₁ := by
  have hs := (Scaled.const Major.one (d_bound b)).mono
    (show 0 ≤ 15*X+1 by linarith only [h.xpos])
  exact ((h.pre_low.add hs).mono
    (show 15*X+1+1 ≤ 20*X by linarith only [h.amplification,h.large])).le

lemma high₁ : h.work.e₀ ≤ h.work.e₁ :=
  mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (show 15*X ≤ 20*X by linarith only [h.xpos])) (zero_le_one.trans (t_bound b))

lemma cap₁ : truncationFactor b.p * b.midCap h.work.P₀ ≤ h.work.P₁ :=
  ((h.pre_cap.left h.trunc).mono (show G+(G+5*G) ≤ 10*G by linarith only [h.gpos])).le

lemma dim₂ : h.work.d₁+1 ≤ h.work.d₂ := by
  have hs := (Scaled.const Major.one (d_bound b)).mono
    (show 0 ≤ 20*X by linarith only [h.xpos])
  have ht := Scaled.exact_mul (20*X) (zero_le_one.trans (d_bound b))
  exact ((ht.add hs).mono (show 20*X+1 ≤ 26*X by linarith only [h.amplification,h.large])).le

lemma high₂ : h.work.e₁ ≤ h.work.e₂ :=
  mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (show 20*X ≤ 26*X by linarith only [h.xpos])) (zero_le_one.trans (t_bound b))

lemma cap₂ : padFactor (b.p+b.q)*h.work.P₁ ≤ h.work.P₂ := by
  have ht := Scaled.exact_mul (10*G) (zero_le_one.trans b.start.hP)
  exact ((ht.left h.pad).mono (show G+10*G ≤ 40*G by linarith only [h.gpos])).le

lemma slope₂ : h.work.S₁*2 ≤ h.work.S₂ := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((Major.two.mono (show 1 ≤ 6*X by linarith only [h.amplification,h.large])).le)
    (zero_le_one.trans h.slope_one)

lemma dim (g : Next b G X V) : 2*h.work.d₂+1 ≤ b.finish.W*b.l := by
  have hs := (Scaled.const Major.one (d_bound b)).mono
    (show 0 ≤ 1+26*X by linarith only [h.xpos])
  have ht := (Scaled.exact_mul (26*X) (zero_le_one.trans (d_bound b))).left Major.two
  apply le_trans _ (mul_le_mul_of_nonneg_right g.width (zero_le_one.trans (l_bound b)))
  rw [mul_assoc]
  exact ((ht.add hs).mono
    (show 1+26*X+1 ≤ 30*X by linarith only [h.amplification,h.large])).le

lemma high (g : Next b G X V) : 2*h.work.e₂ ≤ b.finish.W*b.t := by
  have ht := zero_le_one.trans (t_bound b)
  have hx := (Scaled.exact_mul (26*X) ht).left Major.two
  apply le_trans _ (mul_le_mul_of_nonneg_right g.width ht)
  exact ((hx.mono (show 1+26*X ≤ 30*X by linarith only [h.amplification,h.large])).le.trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (exp_pos _).le b.start.hW) ht))

lemma cap (g : Next b G X V) : truncationFactor b.p*(2*h.work.P₂) ≤ b.finish.P := by
  have ht := (Scaled.exact_mul (40*G) (zero_le_one.trans b.start.hP)).left Major.two
  exact ((ht.left h.trunc).mono (by linarith only [h.large] : G+(1+40*G) ≤ 50*G)).le.trans g.coeff

end Frame

end LogRank.ScaleStep
