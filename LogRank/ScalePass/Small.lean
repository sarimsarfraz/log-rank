module
public import LogRank.ScalePass.Cost

/-! The terminal call at dimensions nine through twenty. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePass
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {s : Stage} {A U W δ a b x y u v : ℝ} {n m i j k p q : ℕ}

namespace Plan
variable (h : Plan s m A n U W δ)
include h

lemma field : W ≤ s.T := h.width_bound (h.width.mono (h.lad.start _))

lemma power_bound (hi : (i:ℝ) ≤ A) (hp : (p:ℝ) ≤ A) :
    (s.T^i)^p ≤ s.K^s.D := by
  have hk := s.hk0.le
  rw [Stage.T,← rpow_mul_natCast hk,← rpow_mul_natCast hk]
  exact power_up _ (h.dimension
    ((mul_le_of_le_one_left (by positivity) (alpha_small s)).trans hi) hp (by positivity))

lemma space (hi : (i:ℝ) ≤ A) : s.T^i ≤ s.K^s.D := by
  simpa only [pow_one] using h.power_bound hi (show ((1:ℕ):ℝ) ≤ A by
    rw [Nat.cast_one]; exact h.lad.base_one)

lemma save (hi : i ≤ 20) (ha : 1/10 ≤ a) :
    Major (s.T^i*(4*s.K^(-a/3))) (-100000*level A U 242) := by
  have hc : 63*s.α ≤ a := by
    have hh := alpha_rate s
    unfold base at hh
    linarith only [hh,ha]
  have hr := mul_le_mul_of_nonneg_left hc (log_nonneg s.hk')
  have hz := mul_le_mul_of_nonneg_right
    (show (i:ℝ) ≤ 20 by exact_mod_cast hi) (mul_nonneg (log_nonneg s.hk') s.hα.le)
  refine (((Major.scale s.hk0 s.α).pow i).mul (four_major.mul
    (Major.scale s.hk0 (-a/3)))).mono ?_
  linarith only [h.reserves.extra,h.reserves.large,hr,hz]

lemma small_error :
    wordLoss m 1*√(W*s.T^20*(4*s.K^(-(1/8:ℝ)/3))) ≤ δ := by
  have hw := h.word_bound (Major.one.mono (show 0 ≤ A^8 by positivity))
  have hx := h.width.mul (h.save (le_refl 20) (show (1:ℝ)/10 ≤ 1/8 by norm_num))
  have hs : Major (√(W*s.T^20*(4*s.K^(-(1/8:ℝ)/3)))) (-1000*level A U 242) := by
    refine ⟨sqrt_nonneg _,?_⟩
    rw [mul_assoc,Real.sqrt_le_iff,sq,← exp_add]
    exact ⟨(exp_pos _).le,(hx.mono (by
      linarith only [h.lad.start 242,h.lad.pos 242])).le⟩
  refine (hw.mul hs).le_of_inv h.error h.hd ?_
  linarith only [h.lad.power 12,h.lad.mono (show 12 ≤ 242 by decide),
    h.lad.start 242,h.lad.pos 242]

theorem small (hn' : n ≤ 20) :
    SmallEnd s n m W δ (cost s m n n) (1/8) (1/8+gap m) := by
  refine ⟨h.hn,hn',h.hw,h.hd,h.reg_size (by norm_num) (by norm_num)
    (h.width.mono (h.lad.start 242)),?_,h.reserves.for_rate ?_,small_cost _ _ _,h.small_error⟩
  · have hh := h.space (show ((20+1:ℕ):ℝ) ≤ A by push_cast; linarith only [h.big])
    rw [pow_succ'] at hh
    exact (mul_le_mul_of_nonneg_right h.field (pow_nonneg (zero_le_one.trans s.ht) _)).trans hh
  have hh := alpha_rate s
  unfold base at hh
  linarith only [hh]

end Plan

end LogRank.ScalePass
