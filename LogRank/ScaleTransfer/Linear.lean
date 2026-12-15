module

public import LogRank.ScaleTransfer.Words
public import LogRank.ScaleTransfer.Stack
public import LogRank.ScaleTransfer.FilteredTest
public import LogRank.ScaleTransfer.Defect

/-! Bounds on contractions, tensor insertion, and reading a fixed slice. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
  {A : Matrix U V ℝ} {B : Matrix V W ℝ} {R S : ℝ}

lemma Bound.mono (h : Bound A R) (hh : R ≤ S) : Bound A S :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right hh (vnorm_nn _))

lemma Bound.comp (h : Bound A R) (g : Bound B S) (hr : 0 ≤ R) :
    Bound (A * B) (R*S) := by
  intro v
  rw [← mulVec_mulVec,mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (g v) hr)

lemma bounded_small (h : Small A) : Bound A 1 := by
  intro v
  rw [one_mul]
  exact sqrt_le_sqrt (h v)

lemma Bound.small (h : Bound A 1) : Small A := by
  intro v
  rw [← vnorm_sq,← vnorm_sq]
  exact pow_le_pow_left₀ (vnorm_nn _) ((h _).trans_eq (one_mul _)) _

lemma Bound.post (h : Bound A R) (g : Small B) (hr : 0 ≤ R) :
    Bound (A * B) R := by simpa only [mul_one] using h.comp (bounded_small g) hr

lemma Bound.pre (h : Bound B S) (g : Small A) : Bound (A * B) S := by
  simpa only [one_mul] using (bounded_small g).comp h zero_le_one

lemma Bound.scale (h : Bound A R) (s : ℝ) : Bound (s • A) (|s| * R) := by
  intro v
  rw [smul_mulVec,vnorm_scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg s)

lemma Bound.contract (h : Bound A R) (hr : 0 < R) : Small (R⁻¹ • A) := by
  apply Bound.small
  simpa only [abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne'] using h.scale R⁻¹

namespace Coord

lemma insert_bound (v : U → ℝ) :
    Bound (insertLeft (U := V) v) (vnorm v) := by
  intro x
  rw [insertLeft_apply,vnorm_prod]

lemma append_bound (v : V → ℝ) :
    Bound (appendVec (ι := U) v) (vnorm v) := by
  intro x
  rw [appendVec_mul,mul_comm]
  exact (vnorm_prod x v).le

def sliceM (G : Type) (x : U → ℝ) : Matrix G (U × G) ℝ := (insertLeft x)ᵀ

lemma sliceM_apply (x : U → ℝ) (z : U × V → ℝ) :
    sliceM V x *ᵥ z = slice x z := by
  funext j
  simp [sliceM,slice,mulVec,dotProduct,Fintype.sum_prod_type,insertLeft,ite_mul]

lemma sliceM_bound (G : Type) [Fintype G] (x : U → ℝ) :
    Bound (sliceM G x) (vnorm x) := bound_tr (insert_bound _) (vnorm_nn _)

lemma slice_norm (x : U → ℝ) (z : U × V → ℝ) :
    vnorm (slice x z) ≤ vnorm x*vnorm z := by
  rw [← sliceM_apply]
  exact sliceM_bound _ _ _

end Coord

end LogRank.ScaleTransfer
