module
public import LogRank.ScaleStep.Capacity

/-! The overhead of padding, truncating, and passing to real coordinates. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleStep
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {b : Step} {s : Stage} {G X V F H U R B P S d e t z a x y u v : ℝ}
  {n m p q : ℕ}

lemma major_nat (p : ℕ) : Major (p:ℝ) p := Major.cheap (by positivity) (by linarith)
lemma major_succ (p : ℕ) : Major (p+1:ℝ) p := Major.cheap (by positivity) le_rfl

lemma major_pad (p : ℕ) : Major (padFactor p) (4*p) := by
  refine (((major_succ p).pow 2).mul (four_major.pow p)).mono ?_
  push_cast
  linarith

lemma major_real (p : ℕ) : Major (realFactor p) (3*p) := by
  refine (((major_succ p).mul (Major.two.pow p)).mul (Major.two.pow p)).mono ?_
  linarith

lemma major_slot (p : ℕ) : Major (slotFactor p) (3+p) :=
  (Major.two.mul (four_major.mul (major_succ p))).mono (by linarith)

lemma major_trunc (p : ℕ) : Major (truncationFactor p) (6*p+1) := by
  refine (((major_succ p).pow 2).mul ((Major.two.pow p).mul
    (((major_succ p).mul (four_major.pow p)).mul Major.two))).mono ?_
  push_cast
  linarith

lemma major_ten : Major 10 10 := Major.cheap (by norm_num) (by norm_num)
lemma q_size (b : Step) : (b.q:ℝ) = b.p+b.p := by simp [Step.q]

namespace Frame
variable (h : Frame b G X V F H)
include h

lemma trunc : Major (truncationFactor b.p) G :=
  (major_trunc _).mono (by linarith only [h.low,h.large])

lemma pad : Major (padFactor (b.p+b.q)) G :=
  (major_pad _).mono (by push_cast; linarith only [h.low,h.large,q_size b])

lemma response_width (hd : 1 ≤ d) : responseWidth b.p d ≤ exp G*d := by
  have hh := ((Scaled.trivial (zero_le_one.trans hd)).left Major.two).left (major_nat b.p)
  have he := (Scaled.const Major.one hd).mono
    (show 0 ≤ (b.p:ℝ)+(1+0) by positivity)
  exact ((((hh.add he).add (he.mono (by linarith))).left Major.two).mono
    (by linarith only [h.low,h.large])).le

lemma response_slope (hs : 0 ≤ S) : responseSlope b.p S ≤ exp G*S := by
  have hh := ((Scaled.trivial hs).left (major_slot b.p)).right Major.two
  exact ((hh.right Major.two).mono (by linarith only [h.low,h.large])).le

lemma response_cap :
    responseCap b.p b.q (b.s.M*b.M) (b.s.M*b.start.P) ≤ exp G*b.start.P := by
  have hp := (Scaled.trivial (zero_le_one.trans b.start.hP)).left h.multiplier
  have ht := ((hp.left (major_real b.p)).right Major.two).left (h.multiplier.mul h.norm)
  exact (((ht.left (major_pad b.q)).left Major.two).mono
    (by linarith only [h.low,h.large,q_size b])).le

lemma project :
    padFactor b.q*(b.start.P+b.M*b.start.P) ≤ exp G*b.start.P := by
  have hp := Scaled.trivial (zero_le_one.trans b.start.hP)
  have hm := hp.left h.norm
  exact ((((hp.mono (by linarith only [h.large])).add hm).left (major_pad b.q)).mono
    (by linarith only [h.low,h.large,q_size b])).le

lemma mid (hp : 0 ≤ P) : Scaled (b.midCap P) G P := by
  have hh := (Scaled.trivial hp).left h.norm
  exact (hh.left ((major_succ b.p).mul (major_succ b.q))).mono
    (by linarith only [h.low,h.large,q_size b])

lemma high_cap (hp : 0 ≤ P) :
    10*padFactor b.q*realFactor b.p*b.s.M*P ≤ exp G*P := by
  have hh := ((major_ten.mul (major_pad b.q)).mul (major_real b.p)).mul h.multiplier
  exact (((Scaled.trivial hp).left hh).mono (by linarith only [h.low,h.large,q_size b])).le

end Frame

end LogRank.ScaleStep
