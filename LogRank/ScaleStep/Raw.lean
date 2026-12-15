module
public import LogRank.ScaleStep.Work

/-! Uniform raw norm bounds before the two truncations and the residual extraction. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleStep
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {b : Step} {s : Stage} {G X V F H U R B P S d e t z a x y u v : ℝ}
  {n m p q : ℕ}

lemma triple (b : Step) : b.p+b.q ≤ slots b := by
  have := slots_bound b
  unfold Step.q
  omega

lemma slope_two (n : ℕ) (hn : 1 ≤ n) : raise n ≤ 2 := by
  unfold raise
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [one_div_le_one_div_of_le zero_lt_one hh]

namespace Frame
variable (h : Frame b G X V F H)
include h

lemma poly_power (hq : q ≤ slots b) (hp : Major P X) (hs : Major S (3*V+100*X)) :
    Major (P*S^q) (5*(slots b:ℝ)*(V+100*X)) := by
  have hx := h.xpos
  have hv := h.vnn
  have hz : (q:ℝ) ≤ slots b := by exact_mod_cast hq
  refine (hp.mul (hs.pow q)).mono ?_
  have hh := mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ 3*V+100*X)
  have hu := le_mul_of_one_le_left hx.le (slots_real b)
  linarith only [hh,hu,hx,mul_nonneg hv (Nat.cast_nonneg (α := ℝ) (slots b))]

lemma raw_le : 5*(slots b:ℝ)*(V+100*X) ≤ F/20 := by
  have hx := h.xpos
  have hv := h.vnn
  have ht := le_self_pow₀ (slots_real b) (by decide : (2:ℕ) ≠ 0)
  linarith only [h.raw,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ V+100*X)]

lemma raw_power (hq : q ≤ slots b) (hp : Major P X) (hs : Major S (3*V+100*X)) :
    Major (P*S^q) (F/20) := (h.poly_power hq hp hs).mono h.raw_le

lemma power : Major (b.start.P*b.start.S^b.p) (F/20) :=
  h.raw_power (by have := slots_bound b; omega)
    (h.coeff.mono (by linarith only [h.xpos])) (h.slope.mono (by linarith only [h.xpos,h.vnn]))

lemma double_raw :
    b.start.P*b.start.S^b.p*(b.start.P*b.start.S^b.p) ≤ exp F :=
  ((h.power.mul h.power).mono (by linarith only [h.fpos])).le

lemma norm_raw :
    4*((b.s.M*b.M)*(b.start.P*b.start.S^b.p*4)) ≤ exp F :=
  ((four_major.mul ((h.multiplier.mul h.norm).mul (h.power.mul four_major))).mono
    (by linarith only [h.xf,h.amplification,h.large])).le

lemma mid_le : midSlope b.n V X ≤ 2+2*(V+20*X) := by
  have ht := slope_two b.n (by have := b.hn; omega)
  unfold midSlope
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ V+20*X by linarith only [h.xpos,h.vnn])]

lemma active_raw :
    (exp (G/20)*h.work.P₁*h.work.S₁^b.p)^(slots b) ≤ exp F := by
  have hp : Major (exp (G/20)*h.work.P₁) X :=
    ((Major.exp_self (G/20)).mul ((Major.exp_self (10*G)).mul h.coeff)).mono
      (by linarith only [h.amplification,h.large])
  have hs : Major h.work.S₁ (3*V+100*X) := (Major.exp_self (midSlope b.n V X)).mono
    (by linarith only [h.mid_le,h.xpos,h.amplification,h.large,h.vnn])
  have hh := h.poly_power (by have := slots_bound b; omega : b.p ≤ slots b) hp hs
  exact ((hh.pow (slots b)).mono (by linarith only [h.raw,h.fpos])).le

end Frame

end LogRank.ScaleStep
