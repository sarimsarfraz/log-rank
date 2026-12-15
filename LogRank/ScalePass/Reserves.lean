module
public import LogRank.ScalePass.Plan

/-! Polynomial dimension, precision and growth requirements for one pass. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePass
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {s : Stage} {A U W δ a b x y u v : ℝ} {n m i j k p q : ℕ}

lemma Shape.gain (h : Shape s m A) : logGain s ≤ 2*A^5 := by
  have ha : 1 ≤ A := by linarith only [h.big]
  have hi : 1/s.a ≤ A := (one_div_le_one_div_of_le s.hα
    (show s.α ≤ s.a by unfold Stage.a gaugeRate; linarith only [s.hα])).trans h.alpha
  have hd : s.D+1 ≤ 2*A^3 := by linarith only [h.dim,s.hd]
  calc
    logGain s = s.C*(s.D+1)*(1/s.a) := by unfold logGain; ring
    _ ≤ A*(2*A^3)*A := by
      have := s.hd
      have := s.hc
      have := s.ha0
      gcongr
      exact h.main
    _ = _ := by ring

namespace Plan
variable (h : Plan s m A n U W δ)
include h

lemma level_cost : 1000000*level A U 242 * A ≤ log s.K := by
  have h₁ := h.lad.factor 243
  have h₂ := h.lad.factor 244
  have h₃ := h.lad.mono (show 245 ≤ 300 by decide)
  have h₄ := le_self_pow₀ (h.lad.ge 300) (show degree s ≠ 0 by unfold degree; omega)
  have hh : level A U 243 = A * level A U 242 := level_succ _ _ _
  linarith only [h₁,h₂,h₃,h₄,hh,h.clock,h.lad.ge 243]

lemma affordable (ha : 0 < a) (hi : 1/a ≤ A) :
    1000000*level A U 242 ≤ log s.K*a := by
  rw [← div_le_iff₀ ha,div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left hi (by have := h.lad.pos 242; positivity)).trans h.level_cost

lemma moderate (hj : j ≤ degree s) : (2000*level A U 242)^j ≤ log s.K := by
  have hu : 2000*level A U 242 ≤ level A U 300 :=
    by linarith only [h.lad.rise (show 242 < 300 by decide),h.lad.pos 242]
  exact (pow_le_pow_left₀ (by have := h.lad.pos 242; positivity) hu j).trans
    ((pow_le_pow_right₀ (h.lad.ge 300) hj).trans h.clock)

lemma gain : logGain s ≤ level A U 6 :=
  by linarith only [h.toShape.gain,h.lad.power 5,h.lad.factor 5,h.lad.pos 5]

lemma reserves : Reserves s (level A U 242) := by
  refine ⟨?_,?_,?_,?_,h.gain.trans (h.lad.mono (by decide)),h.affordable s.hα h.alpha,
    h.moderate (by unfold degree; omega),h.moderate (by unfold degree; omega)⟩
  · linarith only [h.lad.hundred (show 1 ≤ 242 by decide)]
  · rw [h.dim]
    exact (h.lad.power 3).trans (h.lad.mono (by decide))
  · exact h.alpha.trans (h.lad.base_le (by decide))
  · rw [h.xi,one_div_one_div]
    exact (h.lad.power 100).trans (h.lad.mono (by decide))

lemma gap_cost : 1000000*level A U 242 ≤ log s.K*gap m :=
  h.affordable (gap_pos _) h.gap_inv

lemma threshold : level A U 242 ≤ log s.K*s.α :=
  by linarith only [h.reserves.extra,h.reserves.large]

lemma width_bound (hx : Major x (level A U 242)) : x ≤ s.T :=
  hx.le_pow s.hk0 h.threshold

lemma reg_size (ha : 0 < a) (ha' : a ≤ 1/5) (hx : Major x (level A U 242)) :
    s.RegSize a (a+gap m) x := by
  have hg := gap_pos m
  have hq := h.reserves
  have hd := s.hd
  have ht : log (2+x) ≤ level A U 242+1 :=
    ((Major.two.mono (h.lad.ge 242)).add_same hx).log_le
      (add_pos_of_pos_of_nonneg zero_lt_two hx.nn)
  refine ⟨s.hk,s.hd,ha,by linarith,by linarith only [ha',gap_le m],hq.for_reg ?_ ?_⟩
  · rw [add_sub_cancel_left]
    have h₁ := log_nonneg (show 1 ≤ 2+x by linarith only [hx.nn])
    have h₂ := log_nonneg (show 1 ≤ 2*s.D by linarith only [hd])
    positivity
  · rw [add_sub_cancel_left]
    linarith only [hq.large,hq.dim,ht,log_le_sub_one_of_pos (show 0 < 2*s.D by linarith),
      h.gap_inv,h.lad.base_le (show 1 ≤ 242 by decide)]

end Plan

end LogRank.ScalePass
