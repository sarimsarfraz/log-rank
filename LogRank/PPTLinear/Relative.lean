module
public import LogRank.PPTLinear.Scalar

/-!
# Relative entropy and inverse-weighted quadratic forms in two eigenbases
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Linear
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {J : Type} [Fintype J] [DecidableEq J]

def rel (A B : State J) := (A.A * (A.logM - B.logM)).trace.re

def quadratic (A : State J) (D : Mat J) := (A.A⁻¹ * D^2).trace.re

def overlap (A B : State J) (i j : J) := ‖(A.basisMᴴ * B.basisM) i j‖^2

lemma overlap_swap (A B : State J) (i j : J) : overlap B A j i = overlap A B i j := by
  have he : B.basisMᴴ * A.basisM = (A.basisMᴴ * B.basisM)ᴴ := by simp
  rw [overlap,overlap,he,conjTranspose_apply,Complex.star_def,Complex.norm_conj]

lemma cols (A B : State J) (j : J) : ∑ i, overlap A B i j = 1 := by
  apply cols_sq
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc A.basisM,A.right,Matrix.one_mul,B.left]

lemma rows (A B : State J) (i : J) : ∑ j, overlap A B i j = 1 := by
  simpa only [overlap_swap B A] using cols B A i

lemma cross (A B : State J) (f g : ℝ → ℝ) :
    (A.op (fun t => f t) * B.op (fun t => g t)).trace.re =
      ∑ i, ∑ j, overlap A B i j * (f (A.eig i) * g (B.eig j)) := by
  let M := A.basisMᴴ * B.basisM
  let F := diagonal fun i => (f (A.eig i) : ℂ)
  let H := diagonal fun i => (g (B.eig i) : ℂ)
  have he : A.op (fun t => f t) * B.op (fun t => g t) =
      A.basisM * (F * (M * H * Mᴴ)) * A.basisMᴴ := by
    simp only [State.op, F, H, M, conjTranspose_mul, conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [A.right,Matrix.mul_one]
  rw [he,trace_mul_cycle,A.left,Matrix.one_mul,trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [diag_apply,F,diagonal_mul,Complex.re_ofReal_mul,H]
  rw [diag_sandwich M (fun j => g (B.eig j)) i,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by unfold M overlap; ring

lemma rel_eq (A B : State J) :
    rel A B = ∑ i, ∑ j, overlap A B i j *
      (A.eig i*(log (A.eig i)-log (B.eig j))-A.eig i+B.eig j) := by
  have he := cross A B id log
  simp only [id_eq, State.spectral] at he
  change (A.A * B.logM).trace.re = _ at he
  have hs (i : J) (v : ℝ) : ∑ j, overlap A B i j * v = v := by rw [← sum_mul, rows, one_mul]
  have ht : ∑ i, ∑ j, overlap A B i j * B.eig j = 1 := by
    rw [sum_comm]
    simp only [← Finset.sum_mul,cols,one_mul,B.eig_sum]
  rw [rel,Matrix.mul_sub,trace_sub,A.trace_log,Complex.sub_re,Complex.neg_re,
    Complex.ofReal_re,he]
  have hh : -A.H = ∑ i, A.eig i * log (A.eig i) := neg_neg _
  simp only [mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,hs,ht,A.eig_sum,hh]
  ring

lemma inverse_op {A : State J} (hA : A.A.PosDef) :
    A.A⁻¹ = A.op (fun x => (x⁻¹:ℝ)) := by
  apply Matrix.inv_eq_right_inv
  rw [← A.spectral,A.op_mul,State.op,← show A.basisM * diagonal (fun _ => (1:ℂ)) *
    A.basisMᴴ = 1 by rw [diagonal_one,Matrix.mul_one,A.right]]
  apply congrArg (fun f : J → ℂ => A.basisM * diagonal f * A.basisMᴴ)
  funext i
  rw [← Complex.ofReal_mul,mul_inv_cancel₀ (A.eig_pos hA i).ne',Complex.ofReal_one]

end LogRank.PPT.Linear
