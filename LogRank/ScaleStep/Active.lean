module
public import LogRank.ScaleStep.Cost

/-! Sizes of the real and complex tests used in the residual comparison. -/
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

lemma active_dim : (b.replacement h.work).width ^ slots b ≤ b.s.K^b.s.D := by
  have hu := h.reserves.large
  have hz := zero_le_one.trans (z_bound b)
  have hd : Scaled h.work.d₁ (3*H) b.z :=
    h.dimension_shift ((Scaled.exact_mul (20*X) (zero_le_one.trans (d_bound b))).mono
      (by linarith only [h.xpos]))
  have he : Scaled h.work.e₁ (3*H) b.z :=
    h.dimension_high ((Scaled.exact_mul (20*X) (zero_le_one.trans (t_bound b))).mono
      (by linarith only [h.xpos]))
  have hx : Scaled b.e (3*H+1) b.z := by
    have ht : b.s.T^b.k ≤ b.z :=
      pow_le_pow_right₀ b.s.ht (by have := b.hk'; omega : b.k ≤ b.n+1)
    exact ((Scaled.of_le ht hz).left h.width).mono (by linarith)
  have hs := (hd.add he).add hx
  have ht := hs.add ((Scaled.trivial hz).mono (by linarith))
  have hw := ht.add ((Scaled.const Major.one (z_bound b)).mono (by linarith))
  have hm : Major (b.m+2:ℝ) (2*H) :=
    Major.cheap (by positivity) (by linarith only [hu,h.mh])
  have hh := hw.left ((Major.cheap (by norm_num : (0:ℝ) ≤ 100) (by linarith : (100:ℝ) ≤ H+1)).mul hm)
  have hl : (b.replacement h.work).width ≤ ceiling b := h.upper (hh.mono (by linarith))
  have h₁ := h.d₁
  have h₂ := h.e₁
  have h₃ := e_bound b
  have h₄ := z_bound b
  have hpos : 0 ≤ (b.replacement h.work).width := by
    change 0 ≤ 100*(b.m+2:ℝ)*(h.work.d₁+h.work.e₁+b.e+b.z+1)
    positivity
  exact (pow_le_pow_left₀ hpos hl _).trans (h.capacity le_rfl)

lemma many_low : b.m*b.l+1 ≤ h.work.a.d := by
  have hh : b.l ≤ h.work.d₁ := by
    have hw : b.l ≤ b.d :=
      le_mul_of_one_le_left (zero_le_one.trans (l_bound b)) b.start.hW
    exact hw.trans (Scaled.up (zero_le_one.trans (d_bound b))
      (show 0 ≤ 20*X by linarith only [h.xpos]))
  have hu := (Scaled.of_le hh (zero_le_one.trans h.d₁)).left (major_nat b.m)
  have hv := (Scaled.const Major.one h.d₁).mono
    (show 0 ≤ (b.m:ℝ)+0 by positivity)
  exact ((hu.add hv).mono (show (b.m:ℝ)+0+1 ≤ G by
    linarith only [h.low,h.large,size_m b])).le

lemma many_high : 8*max h.work.e₁ b.t ≤ h.work.a.e := by
  have hu : b.t ≤ h.work.e₁ := Scaled.up (zero_le_one.trans (t_bound b))
    (show 0 ≤ 20*X by linarith only [h.xpos])
  rw [max_eq_left hu]
  exact mul_le_mul_of_nonneg_right (show 8 ≤ exp G by linarith only [h.large,add_one_le_exp G])
    (zero_le_one.trans h.e₁)

lemma low_saving : Major (b.l⁻¹*b.l⁻¹*b.e) (-100000*H) := by
  have he : b.s.T^b.k ≤ b.s.T^b.n := pow_le_pow_right₀ b.s.ht b.hk'
  exact h.reserves.gap_square h.width (zero_le_one.trans (e_bound b))
    (mul_le_mul_of_nonneg_left he h.width.nn) le_rfl

end Frame

end LogRank.ScaleStep
