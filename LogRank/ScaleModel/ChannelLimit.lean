module
public import LogRank.ScaleModel.PowerLimit

/-! The projection estimates fit within the polynomial test allowance. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


namespace ReplaceData

def largeBase (b : ReplaceData) (G : ℝ) := G*b.P*b.S^b.p

namespace Checks
variable {b : ReplaceData} {G R τ δ κ ε : ℝ} (h : b.Checks G R τ δ κ ε)
include h

lemma X_le_G {i : ℕ} {x : ℝ} (hx : PowerLimit b.baseCost i x)
    (hi : i ≤ 100*(b.m+b.p+2)) : x ≤ G := hx.end_le (hi.trans (bigQ b)) h.hG

lemma projX : PowerLimit b.baseCost (12*(b.p+1)) b.projectionCap :=
  ⟨h.twoX,pow_nonneg (by linarith only [h.twoX]) _,le_rfl⟩

lemma projG : b.projectionCap ≤ G := h.X_le_G h.projX (by omega)
lemma proj1 : 1 ≤ b.projectionCap := one_le_pow₀ (by linarith only [h.twoX])
lemma inputG : b.inputCap ≤ G := h.X_le_G h.inputX (by omega)
lemma witnessG : b.witnessCap ≤ G := h.X_le_G h.witnessX (by omega)
lemma capG : b.cap ≤ G := h.X_le_G h.capX (by omega)

lemma pinCost {n : ℕ} (hn : n ≤ b.m) :
    b.witnessCap*b.cap^n ≤ b.projectionCap :=
  ((h.witnessX.mul (h.capX.pow n)).inc (by have := h.hp; omega :
    b.m+2+2*n ≤ 12*(b.p+1))).le

lemma tensorCost {n : ℕ} (hn : n ≤ b.m) :
    (4*b.cap)^n*(b.witnessCap*4^n) ≤ b.projectionCap := by
  have hp := h.hp
  have h4 := h.X 4 (by norm_num) (by norm_num)
  exact ((((h4.mul h.capX).pow n).mul (h.witnessX.mul (h4.pow n))).inc
    (by omega : (1+2)*n+(b.m+2+1*n) ≤ 12*(b.p+1))).le

lemma groupCost : b.projectionCap*(b.cap+b.cap) ≤ G :=
  h.X_le_G (h.projX.mul (h.capX.add h.capX)) (by omega)

lemma groupAllowance :
    groupCap b.p b.a.q b.projectionCap (b.s.M*b.P) ≤ G*b.a.P := by
  have ht : 0 ≤ padFactor b.a.q*realFactor b.p*b.s.M*b.P := by
    have := b.s.hm
    have := h.hP
    unfold padFactor realFactor
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.cap h.G0.le)
  unfold groupCap
  linarith only [mul_le_mul_of_nonneg_right h.projG ht,mul_nonneg h.G0.le ht]

lemma hpad : padFactor b.a.q ≤ b.a.P := by
  have hr : 1 ≤ realFactor b.p := by
    unfold realFactor
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ (by norm_num))
  have hp : 0 ≤ padFactor b.a.q := by unfold padFactor; positivity
  have he := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 10) hr) b.s.hm) h.hP
  refine (le_mul_of_one_le_right hp he).trans ?_
  linarith only [h.cap]

lemma hwidth : 2 ≤ b.a.d := by
  have ht := h.low
  unfold responseWidth at ht
  linarith only [ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) b.p) (zero_le_one.trans h.hd)]

lemma hslope : 2 ≤ b.a.S := by
  have ht := h.slope
  unfold responseSlope slotFactor at ht
  linarith only [ht,h.hS,mul_nonneg (Nat.cast_nonneg (α := ℝ) b.p) (zero_le_one.trans h.hS)]

lemma last : b.t ≤ b.a.e := by
  have ht := h.high
  linarith only [ht,h.ht,h.hl,le_max_right b.e b.t]

lemma plan : ManyPlan b.a b.m b.l b.t b.projectionCap G := by
  have hl := zero_lt_one.trans_le h.hl
  refine ⟨h.many,h.last,h.hp.trans ((Nat.le_add_right _ _).trans h.degree.ge),
    ?_,h.hslope,hl,hl.trans_le h.ht,h.hm,h.projG⟩
  have h2 := h.X 2 (by norm_num) (by norm_num)
  have hb := h.X_le_G ((h2.pow b.m).mul (h.projX.mul (h.mX.pow b.m))) (by omega)
  rw [productCap,mul_comm G]
  exact mul_le_mul h.hpad hb (by have := h.proj1; positivity) (zero_le_one.trans b.a.hP)

lemma countCost {n : ℕ} (hn : n ≤ b.m) :
    1+2*(n:ℝ)+4^n ≤ G := by
  have ht := h.mX.mono (Nat.cast_nonneg n) (Nat.cast_le.mpr hn)
  exact h.X_le_G (((PowerLimit.one h.twoX).add ((h.X 2 (by norm_num) (by norm_num)).mul ht)).add
    ((h.X 4 (by norm_num) (by norm_num)).pow n)) (by omega)

lemma GY : G ≤ b.largeBase G :=
  (le_mul_of_one_le_right h.G0.le h.hP).trans
    (le_mul_of_one_le_right (mul_nonneg h.G0.le (zero_le_one.trans h.hP)) (one_le_pow₀ h.hS))

lemma Y (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ G) : PowerLimit (b.largeBase G) 1 x :=
  PowerLimit.basic (h.twoG.trans h.GY) hx (hx'.trans h.GY)

lemma rawY : PowerLimit (b.largeBase G) 1 b.raw := by
  refine PowerLimit.basic (h.twoG.trans h.GY) (zero_le_one.trans h.raw1) ?_
  have := h.hP
  have := h.hS
  unfold raw largeBase
  gcongr
  exact h.X_le_G h.MX (by omega)

lemma Y_le_R {i : ℕ} {x : ℝ} (hx : PowerLimit (b.largeBase G) i x)
    (hi : i ≤ 100*(b.m+b.p+2)) : x ≤ R := hx.end_le (hi.trans (bigQ b)) h.hR

lemma rawR : b.raw ≤ R := h.Y_le_R h.rawY (by omega)

lemma groupRaw : b.projectionCap*(b.raw*4) ≤ R/4 := by
  have h4 := h.Y 4 (by norm_num) ((by norm_num : (4:ℝ) ≤ 100).trans h.bigG)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  exact h.Y_le_R (((h.Y _ h.projX.nn h.projG).mul (h.rawY.mul h4)).mul h4) (by omega)

lemma deltaRaw {n : ℕ} (hn : n ≤ b.m) :
    b.witnessCap*(b.raw^n*(1+n)) ≤ R := by
  have hx := (h.mX.mono (Nat.cast_nonneg n) (Nat.cast_le.mpr hn))
  have hy := h.Y _ hx.nn (h.X_le_G hx (by omega))
  exact h.Y_le_R ((h.Y _ h.witnessX.nn h.witnessG).mul
    ((h.rawY.pow n).mul ((PowerLimit.one (h.twoG.trans h.GY)).add hy))) (by omega)

end Checks
end ReplaceData
end LogRank.ScaleModel
