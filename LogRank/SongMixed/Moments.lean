module
public import LogRank.SongMixed.Identity

/-!
# Moment estimates

All normalizations here are with respect to the original laws, including
the zero lists. The contraction used in the dual estimate comes from the
covariance of input coordinates and traces of quadratic forms.
-/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Mix
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {Ω ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]

def weight (σ v : ι → ℝ) : ℝ := ∑ i, (v i)^2 / σ i
def center (N : ι → Mat ι) (l : ι) : ℝ := (face N l).trace
def total (N : ι → Mat ι) : ℝ := ∑ l, hs2 (face N l)
def defect (N : ι → Mat ι) (v : ι → ℝ) : ℝ := ∑ l, (feature N v l - center N l)^2

section White
variable {p : Law Ω} {u : Ω → ι → ℝ} (h : White p u)
include h

lemma dot_sq (a : ι → ℝ) : p.E (fun w => (u w ⬝ᵥ a)^2) = a ⬝ᵥ a := by
  have he := congrArg (fun A => quad A a) h
  simpa only [second,quad_sum,quad_smul,quad_projector,quad_one,Law.E] using he

lemma lin_sq (B : Mat ι) (j : ι) :
    p.E (fun w => ((u w ᵥ* B) j)^2) = ∑ i, (B i j)^2 := by
  simpa only [vecMul_apply,col_def,transpose_apply,dotProduct,sq] using dot_sq h (B.col j)

lemma hs_lin (B : Mat ι) :
    p.E (fun w => (u w ᵥ* B) ⬝ᵥ (u w ᵥ* B)) = hs2 B := by
  have he (v : ι → ℝ) : v ⬝ᵥ v = ∑ i, (v i)^2 := by simp only [dotProduct,sq]
  simp only [he,Law.E_sum,lin_sq h,hs2]
  exact sum_comm

lemma hs_weight (σ : ι → ℝ) (B : Mat ι) :
    p.E (fun w => weight σ (u w ᵥ* B)) = ∑ i, ∑ j, (B i j)^2 / σ j := by
  simp only [weight,div_eq_mul_inv,Law.E_sum,Law.E_mul_right,lin_sq h,sum_mul]
  exact sum_comm

lemma hs_blend (N : ι → Mat ι) : p.E (fun w => hs2 (blend N (u w))) = total N := by
  have he (j l : ι) : p.E (fun w => (blend N (u w) j l)^2) = ∑ i, (N i j l)^2 := by
    simpa only [blend,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,dotProduct,sq] using
      dot_sq h (fun i => N i j l)
  simp only [hs2,Law.E_sum,he,total,face,of_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end White

omit [DecidableEq ι] in
lemma defect_bound {p : Law Ω} {u : Ω → ι → ℝ} {V : ℝ}
    (hv : Quadratic p u V) (N : ι → Mat ι) :
    p.E (fun w => defect N (u w)) ≤ V * total N := by
  simp only [defect,Law.E_sum,total,mul_sum]
  exact sum_le_sum fun l _ => hv _

private lemma energy_axis (N : ι → Mat ι) (l : ι) :
    quad (energy N) (Pi.single l 1) = hs2 (face N l) := by
  simp only [energy_quad,mulVec_single,show MulOpposite.op (1:ℝ) = 1 from rfl,
    one_smul,hs2,face,of_apply,col_def,transpose_apply]

omit [DecidableEq ι] in
private lemma center_sq (N : ι → Mat ι) (a : ι → ℝ) :
    (center N ⬝ᵥ a)^2 ≤ (Fintype.card ι:ℝ) * quad (energy N) a := by
  have he : center N ⬝ᵥ a = ∑ i, (N i *ᵥ a) i := by
    simp only [center,face,Matrix.trace,Matrix.diag_apply,of_apply,mulVec,dotProduct,sum_mul]
    exact sum_comm
  rw [he,energy_quad]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum (g := fun i => ∑ j, ((N i *ᵥ a) j)^2) (f := fun i => ((N i *ᵥ a) i)^2)
      (fun i _ => single_le_sum (fun j _ => sq_nonneg _) (mem_univ i))) (by positivity))
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ))
    (fun i => (N i *ᵥ a) i)

namespace Test
variable {D : Test Ω ι} {V : ℝ} {σ : ι → ℝ}

lemma total_bound (h : D.Good σ V) (hd : 0 < Fintype.card ι) :
    D.p.E (fun w => total (D.N w)) ≤ 11/10^6 := by
  have he (l : ι) :
      (Fintype.card ι:ℝ) * D.p.E (fun w => hs2 (face (D.N w) l)) ≤ 11/10^6 := by
    simpa only [energy_axis,dotProduct_single,Pi.single_eq_same,mul_one] using
      h.direction (Pi.single l 1)
  have hsum := sum_le_sum (s := univ) (fun i _ => he i)
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hsum
  rw [show (fun w => total (D.N w)) = fun w => ∑ l, hs2 (face (D.N w) l) from rfl,Law.E_sum]
  exact le_of_mul_le_mul_left hsum (by exact_mod_cast hd)

lemma center_bound (h : D.Good σ V) (a : ι → ℝ) :
    D.p.E (fun w => (300 * (center (D.N w) ⬝ᵥ a))^2) ≤ a ⬝ᵥ a := by
  have he := D.p.E_mono (fun w _ => center_sq (D.N w) a)
  rw [Law.E_mul_left] at he
  have h₁ := he.trans (h.direction a)
  simp only [mul_pow,Law.E_mul_left]
  have h₂ : 0 ≤ a ⬝ᵥ a := by rw [← quad_one]; exact quad_nonneg PosSemidef.one _
  linarith

def cov (D : Test Ω ι) : Mat ι :=
  (300:ℝ) • ∑ w, D.p w • vecMulVec (center (D.N w)) (D.vec w)

omit [DecidableEq ι] in
lemma cov_dot (a b : ι → ℝ) :
    a ⬝ᵥ (D.cov *ᵥ b) =
      D.p.E (fun w => (300 * (center (D.N w) ⬝ᵥ a)) * (D.vec w ⬝ᵥ b)) := by
  simp only [cov,smul_mulVec,sum_mulVec,dotProduct_smul,dotProduct_sum,
    vecMulVec_mulVec,smul_eq_mul,Law.E,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [dotProduct_comm a]
  change 300 * (D.p w * ((center (D.N w) ⬝ᵥ a) * (D.vec w ⬝ᵥ b))) = _
  ring

lemma contraction (h : D.Good σ V) (b : ι → ℝ) :
    (D.cov *ᵥ b) ⬝ᵥ (D.cov *ᵥ b) ≤ b ⬝ᵥ b := by
  let a := D.cov *ᵥ b
  have h₁ := D.p.E_nonneg (fun w => sq_nonneg
    (300 * (center (D.N w) ⬝ᵥ a) - D.vec w ⬝ᵥ b))
  simp only [sub_sq,mul_assoc,Law.E_add,Law.E_sub] at h₁
  have he : D.p.E (fun w => 2 * (300 * ((center (D.N w) ⬝ᵥ a) * (D.vec w ⬝ᵥ b)))) =
      2 * (a ⬝ᵥ (D.cov *ᵥ b)) := by
    rw [Law.E_mul_left,cov_dot]
    simp only [mul_assoc]
  rw [he,dot_sq h.white] at h₁
  change a ⬝ᵥ a ≤ _
  linarith [center_bound h a]

lemma dual_bound (h : D.Good σ V) {B : Mat ι} (hb : Bounds σ V B) :
    D.p.E (fun w => 2 * (center (D.N w) ⬝ᵥ (D.vec w ᵥ* B))) ≤ 1/75 := by
  have he := (le_abs_self _).trans (hb.dual D.cov (contraction h))
  simp only [cov,Matrix.smul_mul,Finset.sum_mul,trace_sum,trace_smul,smul_eq_mul,
    vecMulVec_mul,trace_vecMulVec] at he
  rw [Law.E_mul_left,Law.E]
  linarith

end Test
end LogRank.SongZhang.Mix
