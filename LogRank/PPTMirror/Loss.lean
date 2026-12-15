module
public import LogRank.PPTMirror.Cross
public import LogRank.PPTMirror.Origin

/-! Affine score differences for an arbitrary pair of registers. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Mirror
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Reflection

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma continuous_readout (T : Mat X) : Continuous (readout T) := by
  unfold readout
  refine Complex.continuous_re.comp ?_
  simp only [trace,diag_apply]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const.matrix_mul continuous_id).matrix_elem i i

lemma readout_add (T A B : Mat X) :
    readout T (A+B) = readout T A + readout T B := by
  rw [readout,readout,readout,Matrix.mul_add,trace_add,Complex.add_re]

lemma readout_smul (T A : Mat X) (a : ℝ) :
    readout T (a • A) = a * readout T A := by
  rw [readout,readout,Matrix.mul_smul,trace_smul,Complex.real_smul]
  simp [Complex.mul_re]

variable (G : State X) (e : (I × J) × K ≃ X) (T : Mat (I × J))

def loss (M : Mat (X × X)) :=
  readout T (original e G.A) - readout (pt T) (cross e M)

lemma loss_neg (M : Mat (X × X)) : loss G e (-T) M = -loss G e T M := by
  have hp : pt (-T) = -pt T := rfl
  simp only [loss,readout,hp,Matrix.neg_mul,trace_neg,Complex.neg_re]
  ring

lemma continuous_loss : Continuous (loss G e T) := by
  unfold loss
  simp only [cross_eq]
  exact continuous_const.sub ((continuous_readout _).comp (continuous_reduce _))

lemma convex_loss (c : ℝ) :
    ConvexOn ℝ (fixed G) (fun M => loss G e T M - c) := by
  refine ⟨convex G,?_⟩
  intro M _ N _ a b _ _ hab
  simp only [loss,cross_eq,reduce_add,reduce_smul,readout_add,readout_smul,smul_eq_mul]
  linarith only [congrArg (fun t => t * (readout T (original e G.A) - c)) hab]

variable [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K]

lemma deviation_eq (z : ℂ) :
    deviation G (G.pull (first e)).rightMarg (G.pull (second e)).rightMarg (G.pull e).rightMarg
      (erase (first e)) (erase (Equiv.refl (I × K))) (erase (second e)) (erase (Equiv.refl (J × K))) T z =
      loss G e T (edge G z) := by
  rw [deviation,eval_zero,reference_eq,reference_eq,starRingEnd_self_apply]
  simp only [loss,edge,cross_eq,reduce_add,reduce_smul,readout_add,readout_smul]
  ring

end LogRank.PPT.Mirror
