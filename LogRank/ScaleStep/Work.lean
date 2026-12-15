module
public import LogRank.ScaleStep.Caps

/-! Explicit choices of the two dictionaries, intermediate dimensions and tolerances. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleStep
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {b : Step} {s : Stage} {G X V F H U R B P S d e t z a x y u v : ℝ}
  {n m p q : ℕ}

lemma inflate_one (hu : 0 ≤ u) (hx : 1 ≤ x) : 1 ≤ exp u*x :=
  one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr hu) hx

def allowance (q : ℕ) (hg : 0 ≤ G) (hd : 1 ≤ d) (he : 1 ≤ e) (hp : 1 ≤ P) (hs : 1 ≤ S) :
    Allowance :=
  ⟨q,exp G*d,exp G*e,exp G*P,exp G*S,
    inflate_one hg hd,inflate_one hg he,inflate_one hg hp,inflate_one hg hs⟩

def midSlope (n : ℕ) (V X : ℝ) := 2+(V+20*X)*raise n

namespace Frame
variable (h : Frame b G X V F H)
include h

lemma slope_base : V ≤ midSlope b.n V X := by
  have hh := le_mul_of_one_le_right
    (show 0 ≤ V+20*X by linarith only [h.vnn,h.xpos]) (one_raise b.n)
  unfold midSlope
  linarith only [hh,h.xpos]

lemma slope_one : 1 ≤ exp (midSlope b.n V X) :=
  one_le_exp_iff.mpr (h.vnn.trans h.slope_base)

def weak : Allowance :=
  allowance b.q h.gpos.le (d_bound b) (t_bound b) b.start.hP b.start.hS

def active : Allowance :=
  allowance b.q h.gpos.le
    (inflate_one (show 0 ≤ 20*X by linarith only [h.xpos]) (d_bound b))
    (inflate_one (show 0 ≤ 20*X by linarith only [h.xpos]) (t_bound b))
    (inflate_one (show 0 ≤ 10*G by linarith only [h.gpos]) b.start.hP) h.slope_one

def work : Work where
  τ := exp (-G)
  d₀ := exp (15*X)*b.d
  e₀ := exp (15*X)*b.t
  P₀ := exp (5*G)*b.start.P
  S₀ := exp (15*X)*b.start.S
  d₁ := exp (20*X)*b.d
  e₁ := exp (20*X)*b.t
  P₁ := exp (10*G)*b.start.P
  S₁ := exp (midSlope b.n V X)
  d₂ := exp (26*X)*b.d
  e₂ := exp (26*X)*b.t
  P₂ := exp (40*G)*b.start.P
  S₂ := exp (6*X)*exp (midSlope b.n V X)
  a := h.active
  ω := exp (-10*G)

lemma tau : 0 < h.work.τ := exp_pos _
lemma tau_le : h.work.τ ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr h.gpos.le)
lemma omega_pos : 0 < h.work.ω := exp_pos _
lemma omega_le : h.work.ω ≤ 1 := exp_le_one_iff.mpr (by linarith only [h.gpos] : -10*G ≤ 0)

lemma d₀ : 1 ≤ h.work.d₀ := inflate_one
  (show 0 ≤ 15*X by linarith only [h.xpos]) (d_bound b)
lemma e₀ : 1 ≤ h.work.e₀ := inflate_one
  (show 0 ≤ 15*X by linarith only [h.xpos]) (t_bound b)
lemma P₀ : 1 ≤ h.work.P₀ := inflate_one
  (show 0 ≤ 5*G by linarith only [h.gpos]) b.start.hP
lemma S₀ : b.start.S ≤ h.work.S₀ := Scaled.up (zero_le_one.trans b.start.hS)
  (show 0 ≤ 15*X by linarith only [h.xpos])

lemma d₁ : 1 ≤ h.work.d₁ := inflate_one
  (show 0 ≤ 20*X by linarith only [h.xpos]) (d_bound b)
lemma e₁ : 1 ≤ h.work.e₁ := inflate_one
  (show 0 ≤ 20*X by linarith only [h.xpos]) (t_bound b)
lemma P₁ : b.start.P ≤ h.work.P₁ := Scaled.up (zero_le_one.trans b.start.hP)
  (show 0 ≤ 10*G by linarith only [h.gpos])
lemma S₁ : b.start.S ≤ h.work.S₁ := (h.slope.mono h.slope_base).le

lemma d₂ : 1 ≤ h.work.d₂ := inflate_one
  (show 0 ≤ 26*X by linarith only [h.xpos]) (d_bound b)
lemma P₂ : 1 ≤ h.work.P₂ := inflate_one
  (show 0 ≤ 40*G by linarith only [h.gpos]) b.start.hP
lemma S₂ : 1 ≤ h.work.S₂ := inflate_one
  (show 0 ≤ 6*X by linarith only [h.xpos]) h.slope_one

end Frame

end LogRank.ScaleStep
