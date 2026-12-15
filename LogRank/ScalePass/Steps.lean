module
public import LogRank.ScalePass.Loss

/-! Simultaneous parameters for every step in the pass. -/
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

variable (hn' : 21 ≤ n) (hk : halfSize n < k) (hk' : k ≤ n)

lemma frame : ScaleStep.Frame (h.stageStep hn' hk hk') (level A U 200) (level A U 202)
    (slope n (n-k) (level A U 202)) (level A U 212) (level A U 242) := by
  have ht := h.top hn' hk hk'
  have hs := h.slots_le hn' hk hk'
  have hw := h.word_bound ht
  refine ⟨h.reserves,gap_pos m,gap_le m,h.gap_inv.trans (h.lad.base_le (by decide)),h.gap_cost,
    rate_ge m n k,rate_le h.hm hk',h.dimension h.bound_n hs (by positivity),
    h.gain.trans (h.cheap (by decide)),h.many,h.low,
    ht.mono ((h.lad.power 8).trans (h.cheap (by decide))),h.units hn' hk hk',h.inv_eta,
    hw.mono ?_,(h.tier_width k).mono (h.lad.mono (by decide)),h.coeff k,Major.exp_self _,
    slope_nn _ _ (h.lad.pos _).le,?_,h.raw hs (by positivity) (Nat.sub_le n k),
    ?_,h.loss hs (by positivity)⟩
  · linarith only [h.lad.power 12,h.cheap (show 12 < 200 by decide),h.lad.pos 200]
  · linarith only [h.lad.rise (show 200 < 202 by decide),h.lad.pos 200]
  · linarith only [h.lad.rise (show 212 < 242 by decide),h.lad.pos 212]

theorem steps : ∃ w, NumericStep replacementCheck ((h.pass hn').step k hk hk') w :=
  ScaleStep.step (h.frame hn' hk hk') (h.next hn' hk hk')

lemma word_cost :
    wordLoss m ((h.pass hn').step k hk hk').B₁ ≤ (h.pass hn').loss :=
  (h.word_bound (h.top hn' hk hk')).le

lemma error_cost : W^m * (exp (-level A U 20)*(exp (A^12)+1)^(n+1)) ≤ δ := by
  have ha := h.at_least (show 1 ≤ 12 by decide)
  have h₁ := (Major.exp_self (A^12)).add_same (Major.one.mono (by linarith only [ha]))
  have h₂ : A^12+1 ≤ level A U 13 :=
    by linarith only [h.lad.power 12,h.lad.factor 12,h.lad.ge 12]
  have h₃ : ((n+1:ℕ):ℝ) ≤ A := by push_cast; linarith only [h.bound_n]
  have h₄ := (h₁.pow (n+1)).mono (h.lad.amp h₃ (by positivity) h₂)
  have h₅ := (h.width.pow m).mono (h.lad.amp
    (show (m:ℝ) ≤ A by linarith only [h.bound_m]) (by positivity) (h.lad.start 13))
  refine (h₅.mul ((Major.exp_self _).mul h₄)).le_of_inv h.error h.hd ?_
  linarith only [h.lad.start 14,h.lad.rise (show 14 < 20 by decide),h.lad.pos 14]

end Plan

end LogRank.ScalePass
