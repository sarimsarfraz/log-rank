module
public import LogRank.ScalePass.Uniform

/-! Controlling value and word costs without using the accumulated slope. -/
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

def stageStep (h : Plan s m A n U W δ) (hn' : 21 ≤ n) (hk : halfSize n < k)
    (hk' : k ≤ n) := (h.pass hn').step k hk hk'

lemma top : Major (h.stageStep hn' hk hk').B₁ (A^8) := by
  have hs := h.at_least (show 1 ≤ 5 by decide)
  have hp := h.powers (show 5 ≤ 7 by decide)
  have h₀ := h.bound_gain.mul (h.value k)
  have h₁ := h₀.add_same (Major.one.mono (by linarith only [hs,hp]))
  have h₂ := h₁.add_same (Major.one.mono (by linarith only [hs,hp]))
  have h₃ := h.bound_gain.add_same (Major.one.mono (by linarith only [hs]))
  have ht : Major 10 10 := Major.cheap (by norm_num) (by norm_num)
  exact ((ht.mul h₂).mul h₃).mono (by
    linarith only [hs,hp,h.grow (show 7 < 8 by decide)])

lemma unit_bound : Major (ScaleStep.unitCost (h.stageStep hn' hk hk')) (A^9) := by
  have hs := h.at_least (show 1 ≤ 5 by decide)
  have hp := h.powers (show 5 ≤ 8 by decide)
  have h₀ : Major (100*(m+(arity (n+m):ℝ)+2)) (A^8) :=
    Major.cheap (by positivity) (by
      linarith only [h.size,h.a_large,h.powers (show 7 ≤ 8 by decide)])
  have h₁ := h.main_gain.add (h.top hn' hk hk')
    (by linarith only [hs]) (by linarith only [hs,hp])
  have h₂ := h₁.add_same (Major.one.mono (by linarith only [hs,hp]))
  exact (h₀.mul h₂).mono (by
    linarith only [h.grow (show 8 < 9 by decide),hp,hs])

lemma slots_le : (ScaleStep.slots (h.stageStep hn' hk hk'):ℝ) ≤ A := h.count

lemma units : Major ((ScaleStep.unitCost (h.stageStep hn' hk hk'))^
    (ScaleStep.slots (h.stageStep hn' hk hk'))) (level A U 200/20) := by
  refine ((h.unit_bound hn' hk hk').pow _).mono ?_
  have ht := h.lad.amp (h.slots_le hn' hk hk') (by positivity) (h.lad.power 9)
  linarith only [ht,h.lad.rise (show 10 < 200 by decide),h.lad.pos 10]

lemma value_grow (i : ℕ) :
    exp ((i+1:ℝ)*A^6)+3+s.bound*(s.bound*exp ((i+1:ℝ)*A^6)+1) ≤
      exp ((i+1+1:ℝ)*A^6) := by
  have hs := h.at_least (show 1 ≤ 5 by decide)
  have hp : 0 ≤ (i+1:ℝ)*A^6 := by positivity
  have ht := Major.exp_self ((i+1:ℝ)*A^6)
  have h₀ := h.bound_gain.mul ht
  have h₁ := h₀.add_same (Major.one.mono (by linarith only [hs,hp]))
  have h₂ := h.bound_gain.mul h₁
  have h₃ := ht.add (Major.cheap (by norm_num : (0:ℝ) ≤ 3)
    (by norm_num : (3:ℝ) ≤ 3+1)) hp (by norm_num)
  exact (((h₃.mono (by linarith only [hs])).add_same h₂).mono (by
    linarith only [h.grow (show 5 < 6 by decide),hs])).le

lemma next (hn' : 21 ≤ n) (hk : halfSize n < k) (hk' : k ≤ n) :
    ScaleStep.Next (h.stageStep hn' hk hk') (level A U 200) (level A U 202)
      (slope n (n-k) (level A U 202)) := by
  have hr : n-(k-1) = n-k+1 := by omega
  constructor
  · change exp _ * (h.tier k).P ≤ (h.tier (k-1)).P
    simp only [tier,hr,Nat.cast_add,Nat.cast_one,← exp_add,exp_le_exp]
    exact le_of_eq (by ring)
  · change exp _ ≤ (h.tier (k-1)).S
    simp only [tier,hr,exp_le_exp]
    exact slope_succ _ _ (h.lad.pos _).le
  · change exp _ * (h.tier k).W ≤ (h.tier (k-1)).W
    simp only [tier,hr,Nat.cast_add,Nat.cast_one,← exp_add,exp_le_exp]
    exact le_of_eq (by ring)
  · change (h.tier k).B+3+s.bound*(s.bound*(h.tier k).B+1) ≤ (h.tier (k-1)).B
    simp only [tier,hr,Nat.cast_add,Nat.cast_one]
    exact h.value_grow _

end Plan

end LogRank.ScalePass
