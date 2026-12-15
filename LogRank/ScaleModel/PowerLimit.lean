module
public import LogRank.ScaleModel.Fresh

/-! Elementary power estimates used in the one-step comparison. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


structure PowerLimit (A : ℝ) (i : ℕ) (x : ℝ) : Prop where
  base : 2 ≤ A
  nn : 0 ≤ x
  le : x ≤ A^i

namespace PowerLimit
variable {A x y : ℝ} {i j n : ℕ}

lemma basic (hA : 2 ≤ A) (hx : 0 ≤ x) (h : x ≤ A) : PowerLimit A 1 x :=
  ⟨hA,hx,by simpa using h⟩

lemma self (hA : 2 ≤ A) : PowerLimit A 1 A :=
  basic hA (by linarith) le_rfl

lemma one (hA : 2 ≤ A) : PowerLimit A 0 1 :=
  ⟨hA,zero_le_one,by rw [pow_zero]⟩

lemma mono (h : PowerLimit A i x) (hy : 0 ≤ y) (hxy : y ≤ x) : PowerLimit A i y :=
  ⟨h.base,hy,hxy.trans h.le⟩

lemma inc (h : PowerLimit A i x) (hi : i ≤ j) : PowerLimit A j x :=
  ⟨h.base,h.nn,h.le.trans (pow_le_pow_right₀ (by linarith only [h.base]) hi)⟩

lemma of_base (h : PowerLimit A i x) (ha : A ≤ y) : PowerLimit y i x :=
  ⟨h.base.trans ha,h.nn,h.le.trans (pow_le_pow_left₀ (by linarith only [h.base]) ha i)⟩

lemma mul (h : PowerLimit A i x) (g : PowerLimit A j y) : PowerLimit A (i+j) (x*y) :=
  ⟨h.base,mul_nonneg h.nn g.nn,by
    rw [pow_add]
    exact mul_le_mul h.le g.le g.nn (h.nn.trans h.le)⟩

lemma pow (h : PowerLimit A i x) (n : ℕ) : PowerLimit A (i*n) (x^n) :=
  ⟨h.base,pow_nonneg h.nn _,by rw [pow_mul]; exact pow_le_pow_left₀ h.nn h.le _⟩

lemma add (h : PowerLimit A i x) (g : PowerLimit A j y) :
    PowerLimit A (max i j+1) (x+y) := by
  refine ⟨h.base,add_nonneg h.nn g.nn,?_⟩
  have hh := (h.inc (le_max_left i j)).le
  have hg := (g.inc (le_max_right i j)).le
  rw [pow_succ]
  exact (add_le_add hh hg).trans (by rw [← mul_two]; gcongr; exact h.nn.trans hh; exact h.base)

lemma end_le (h : PowerLimit A i x) (hi : i ≤ j) (hA : A^j ≤ y) : x ≤ y :=
  (h.inc hi).le.trans hA

end PowerLimit

namespace ReplaceData

variable (b : ReplaceData)

/-- The gauge cap for an output and the common op bound for a grouped low tuple. -/
def cap := b.s.M*b.B₁
def raw := b.s.M*b.P*b.S^b.p
def inputCap := b.s.bound*b.B₁^b.m
def witnessCap := b.s.M*b.inputCap
def projectionCap := b.baseCost^(12*(b.p+1))

namespace Checks
variable {b} {G R τ δ κ ε : ℝ} (h : b.Checks G R τ δ κ ε)
include h

lemma B1 : 1 ≤ b.B₁ := by
  nlinarith only [h.hB₀,b.s.bound_ge,h.hB₁]

lemma B1' : b.s.bound ≤ b.B₁ := by
  nlinarith only [h.hB₀,b.s.bound_ge,h.hB₁]

lemma M : b.s.M ≤ b.B₁ := by
  refine le_trans ?_ h.B1'
  unfold Stage.bound
  linarith only [b.s.hm]

lemma cap1 : 1 ≤ b.cap := one_le_mul_of_one_le_of_one_le b.s.hm h.B1
lemma raw1 : 1 ≤ b.raw :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le b.s.hm h.hP)
    (one_le_pow₀ h.hS)
lemma input1 : 1 ≤ b.inputCap :=
  one_le_mul_of_one_le_of_one_le b.s.bound_ge (one_le_pow₀ h.B1)
lemma witness1 : 1 ≤ b.witnessCap :=
  one_le_mul_of_one_le_of_one_le b.s.hm h.input1

lemma bigX : 100 ≤ b.baseCost := by
  have h₁ : 1 ≤ (b.m+b.p+2:ℝ) := by linarith
  have h₂ : 1 ≤ b.s.M+b.B₁+1 := by linarith only [h.B1,b.s.hm]
  exact (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 100) h₁).trans
    (le_mul_of_one_le_right (by positivity) h₂)

lemma twoX : 2 ≤ b.baseCost := (by norm_num : (2:ℝ) ≤ 100).trans h.bigX

lemma X (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 100) : PowerLimit b.baseCost 1 x :=
  PowerLimit.basic h.twoX hx (hx'.trans h.bigX)

lemma countX : PowerLimit b.baseCost 1 (b.m+b.p+2) := by
  refine PowerLimit.basic h.twoX (by positivity) ?_
  have h₂ : 1 ≤ b.s.M+b.B₁+1 := by linarith only [h.B1,b.s.hm]
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 100)).trans
    (le_mul_of_one_le_right (by positivity) h₂)

lemma pX : PowerLimit b.baseCost 1 (b.p:ℝ) :=
  h.countX.mono (by positivity) (by linarith)

lemma mX : PowerLimit b.baseCost 1 (b.m:ℝ) :=
  h.pX.mono (by positivity) (Nat.cast_le.mpr h.hp)

lemma B1X : PowerLimit b.baseCost 1 b.B₁ := by
  refine PowerLimit.basic h.twoX (zero_le_one.trans h.B1) ?_
  exact (show b.B₁ ≤ b.s.M+b.B₁+1 by linarith only [b.s.hm]).trans
    (le_mul_of_one_le_left (by linarith only [b.s.hm,h.B1]) (by linarith))

lemma MX : PowerLimit b.baseCost 1 b.s.M :=
  h.B1X.mono (zero_le_one.trans b.s.hm) h.M

lemma boundX : PowerLimit b.baseCost 1 b.s.bound :=
  h.B1X.mono (zero_le_one.trans b.s.bound_ge) h.B1'

lemma capX : PowerLimit b.baseCost 2 b.cap := h.MX.mul h.B1X
lemma inputX : PowerLimit b.baseCost (b.m+1) b.inputCap := by
  simpa only [inputCap,one_mul,add_comm] using h.boundX.mul (h.B1X.pow b.m)
lemma witnessX : PowerLimit b.baseCost (b.m+2) b.witnessCap := by
  apply (h.MX.mul h.inputX).inc
  omega

omit h in
lemma bigQ (b : ReplaceData) : 100*(b.m+b.p+2) ≤ b.Q := by
  unfold Q
  exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

lemma XG : b.baseCost ≤ G := (PowerLimit.self h.twoX).end_le
  (le_trans (by omega) (bigQ b)) h.hG

lemma bigG : 100 ≤ G := h.bigX.trans h.XG
lemma G1 : 1 ≤ G := (by norm_num : (1:ℝ) ≤ 100).trans h.bigG
lemma twoG : 2 ≤ G := (by norm_num : (2:ℝ) ≤ 100).trans h.bigG
lemma GR : G ≤ R := by
  have hh : G ≤ G*b.P*b.S^b.p := (le_mul_of_one_le_right (zero_le_one.trans h.G1) h.hP).trans
    (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans h.G1) (zero_le_one.trans h.hP))
      (one_le_pow₀ h.hS))
  exact hh.trans ((le_self_pow₀ (h.G1.trans hh) (by have := (bigQ b); omega : b.Q ≠ 0)).trans h.hR)

lemma bigR : 100 ≤ R := h.bigG.trans h.GR
lemma R1 : 1 ≤ R := h.G1.trans h.GR
lemma R4 : 4 ≤ R := (by norm_num : (4:ℝ) ≤ 100).trans h.bigR
lemma G0 : 0 < G := zero_lt_one.trans_le h.G1
lemma R0 : 0 < R := zero_lt_one.trans_le h.R1

end Checks
end ReplaceData
end LogRank.ScaleModel
