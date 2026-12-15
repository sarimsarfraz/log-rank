module
public import LogRank.PPTMirror.Erase

/-! The commuting square of two ordinary partial traces. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Mirror
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Reflection

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

variable {G : State X} (e : (I × J) × K ≃ X)

omit [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
lemma second_right (G : State X) :
    (G.pull (second e)).rightMarg.rightMarg = (G.pull e).rightMarg := by
  apply State.ext
  ext x y
  simp only [State.rightMarg_apply,State.pull_apply,Fintype.sum_prod_type]
  rfl

omit [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
lemma first_right (G : State X) :
    (G.pull (first e)).rightMarg.rightMarg = (G.pull e).rightMarg := by
  apply State.ext
  ext x y
  simp only [State.rightMarg_apply,State.pull_apply,Fintype.sum_prod_type]
  rw [sum_comm]
  rfl

omit [Fintype X] in
lemma commute (i : I) (j : J) :
    erase (Equiv.refl (I × K)) i * erase (second e) j =
    erase (Equiv.refl (J × K)) j * erase (first e) i := by
  ext x y
  rw [erase_left,erase_left]
  rfl

theorem square (hG : G.A.PosDef) :
    Data G (G.pull (first e)).rightMarg (G.pull (second e)).rightMarg (G.pull e).rightMarg
      (erase (first e)) (erase (Equiv.refl (I × K))) (erase (second e)) (erase (Equiv.refl (J × K))) := by
  have d := channel hG (first e)
  have z := channel hG (second e)
  have f := channel z.new (Equiv.refl (I × K))
  have g := channel d.new (Equiv.refl (J × K))
  rw [State.pull_refl,second_right] at f
  rw [State.pull_refl,first_right] at g
  exact ⟨d,f,z,g,commute e⟩

theorem nonneg_pd (hG : G.A.PosDef) : 0 ≤ conditional G e :=
  (square e hG).nonneg
end LogRank.PPT.Mirror
