module
public import LogRank.PPTMirror.Square
public import LogRank.PPTSites.Reduction

/-! The value on the left edge is exactly the original two-coordinate measurement. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Mirror
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Reflection

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

variable (G : State X) (e : (I × J) × K ≃ X)

omit [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
lemma original_eq : original e G.A = (G.retain e).A := by
  ext a b
  rw [State.retain_apply]
  rfl

lemma entry_zero (a b : I × J) :
    entry G (G.pull (first e)).rightMarg (G.pull (second e)).rightMarg (G.pull e).rightMarg
      (erase (first e)) (erase (Equiv.refl (I × K))) (erase (second e)) (erase (Equiv.refl (J × K))) a b 0
      = original e G.A b a := by
  rw [entry,Square.step_zero,Square.step_zero,Matrix.mul_assoc,trace_mul_comm]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ _ G.A]
  simp only [trace,diag_apply,erase_right,erase_left]
  rfl

lemma eval_zero (T : Mat (I × J)) :
    (Reflection.eval G (G.pull (first e)).rightMarg (G.pull (second e)).rightMarg (G.pull e).rightMarg
      (erase (first e)) (erase (Equiv.refl (I × K))) (erase (second e)) (erase (Equiv.refl (J × K))) T 0).re
      = readout T (original e G.A) := by
  simp only [Reflection.eval,entry_zero,readout,trace,diag_apply,Matrix.mul_apply]

end LogRank.PPT.Mirror
