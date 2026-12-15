module

public import LogRank.ScaleIteration.Project

/-!
# Error carried through a sequence of affine comparisons
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleIteration
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open MvPolynomial Finset Matrix ScaleFock ScaleTerminal
open scoped Classical Matrix Kronecker

open Function

variable {b : Pass} {k : ℕ}

def tolerance (b : Pass) (k : ℕ) := b.η*((b.loss+1)^(k-b.mid+1)-1)

lemma tolerance_nn (b : Pass) (k : ℕ) : 0 ≤ tolerance b k :=
  mul_nonneg b.hη.le (sub_nonneg.mpr (one_le_pow₀ (by linarith only [b.hloss])))

lemma tolerance_mid (b : Pass) : b.η ≤ tolerance b b.mid := by
  rw [tolerance,Nat.sub_self,zero_add,pow_one,add_sub_cancel_right]
  exact le_mul_of_one_le_right b.hη.le b.hloss

lemma tolerance_step (h : b.Ready replacementCheck) (hk : b.mid < k) (hk' : k ≤ b.n) :
    wordLoss b.m (b.step k hk hk').B₁ * (tolerance b (k-1)+b.η) ≤ tolerance b k := by
  refine (mul_le_mul_of_nonneg_right (h.gain k hk hk')
    (add_nonneg (tolerance_nn _ _) b.hη.le)).trans ?_
  have hs : 1 ≤ b.loss+1 := by linarith only [b.hloss]
  have hp : 1 ≤ (b.loss+1)^(k-b.mid) := one_le_pow₀ hs
  unfold tolerance
  rw [show k-1-b.mid+1 = k-b.mid by omega,pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hp b.hη.le]

lemma tolerance_scale (h : b.Ready replacementCheck) {r : ℕ} (hr : r ≤ b.m) :
    b.W^r * tolerance b b.n ≤ b.δ := by
  have hw : 1 ≤ b.W := (by norm_num : (1:ℝ) ≤ 2).trans b.hw
  have hs : 1 ≤ b.loss+1 := by linarith only [b.hloss]
  refine (mul_le_mul (pow_le_pow_right₀ hw hr) ?_ (tolerance_nn _ _)
    (pow_nonneg (zero_le_one.trans hw) _)).trans h.error
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans
    (pow_le_pow_right₀ hs (Nat.add_le_add_right (Nat.sub_le _ _) _))) b.hη.le

lemma compare_mono {X W : Type} [Fintype X] [Fintype W] {F : Collection X}
    {p k m : ℕ} {T : Tape X F.Z p} {f r : X → F.Z → ℝ} {μ : Law X} {P : T.Form W}
    {δ δ' : ℝ} (h : T.Compare μ f r P k m δ) (hd : δ ≤ δ') :
    T.Compare μ f r P k m δ' := by
  intro I J _ _ _ _ a b hm s t hs ht A hA
  exact (h a b hm s t hs ht A hA).trans hd

end LogRank.ScaleIteration
