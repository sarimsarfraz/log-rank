module
public import LogRank.ScaleStep.Active

/-! The smaller accuracy and the discard thresholds for the residual fit. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleStep
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {b : Step} {s : Stage} {G X V F H U R B P S d e t z a x y u v : ℝ}
  {n m p q : ℕ}

def signal (G : ℝ) := exp (-(G/2))
def retained (G : ℝ) := exp (-(G/2)-G)
def discard (G F : ℝ) := exp (-10*G-4*F)
def additive (G F : ℝ) := exp (-10*G-5*F-10)

namespace Frame
variable (h : Frame b G X V F H)
include h

lemma good_signal : exp (G/20)^4*signal G ≤ b.η/3 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
  have hh := ((Major.exp_self (G/20)).pow 4).mul (Major.exp_self (-(G/2)))
  refine (hh.mul (Major.cheap (by norm_num : (0:ℝ) ≤ 3)
    (by norm_num : (3:ℝ) ≤ 3+1))).le_of_inv h.error b.heta ?_
  push_cast
  linarith only [h.large]

lemma precision : 100*retained G ≤
    ScaleModel.precision b.s.C b.s.D (exp F) b.s.ξ (signal G) (slots b) (slots b) := by
  have hh := retain (exp_pos (-(G/2))) (exp_pos F) (Major.exp_self F)
    (major_inv_exp_neg (G/2)) (Major.cheap (by norm_num : (0:ℝ) ≤ 100) (by norm_num))
    h.second_cost
  rw [retained,exp_sub,← mul_div_assoc]
  exact hh

lemma fit_signal : exp (G/20)^4*√h.work.ω ≤ retained G := by
  change exp (G/20)^4*√(exp (-10*G)) ≤ exp (-(G/2)-G)
  rw [sqrt_exp,← exp_nat_mul,← exp_add]
  apply exp_le_exp.mpr
  push_cast
  linarith only [h.gpos]

lemma small : exp F^4*discard G F ≤ h.work.ω := by
  change exp F^4*exp (-10*G-4*F) ≤ exp (-10*G)
  rw [← exp_nat_mul,← exp_add]
  apply exp_le_exp.mpr
  push_cast
  linarith

lemma inv_discard : Major (discard G F)⁻¹ H :=
  (major_inv_exp _).mono (show -(-10*G-4*F) ≤ H by
    linarith only [h.amplification,h.xf,h.threshold,h.gpos])

lemma inv_additive : Major (additive G F)⁻¹ H :=
  (major_inv_exp _).mono (show -(-10*G-5*F-10) ≤ H by
    linarith only [h.amplification,h.xf,h.threshold,h.large])

lemma small_additive : additive G F ≤ 1 :=
  exp_le_one_iff.mpr (by linarith only [h.gpos,h.fpos] : -10*G-5*F-10 ≤ 0)

omit h in
lemma minor : 2*additive G F*exp F ≤ discard G F := by
  have hh := (Major.two.mul (Major.exp_self (-10*G-5*F-10))).mul (Major.exp_self F)
  exact (hh.mono (show 1+(-10*G-5*F-10)+F ≤ -10*G-4*F by linarith)).le

lemma minor' : additive G F ≤ discard G F/2 := by
  rw [le_div_iff₀ zero_lt_two,mul_comm]
  exact le_trans (le_mul_of_one_le_right
    (by unfold additive; positivity) (one_le_exp_iff.mpr h.fpos.le)) (minor (G := G) (F := F))

lemma weak_signal : retained G ≤ signal G :=
  exp_le_exp.mpr (by linarith only [h.gpos] : -(G/2)-G ≤ -(G/2))

lemma signal_unit : signal G ≤ 1 :=
  exp_le_one_iff.mpr (by linarith only [h.gpos] : -(G/2) ≤ 0)

end Frame

end LogRank.ScaleStep
