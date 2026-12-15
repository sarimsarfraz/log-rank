module
public import LogRank.PPTMulti.Spec
public import LogRank.PPTFlags.Multi
public import LogRank.PPTMirror.Loss

/-! Closed score constraints on the physical partial traces of flagged matrices. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Multi
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real Sites Sample Mirror

variable {X A : Type} {B S R U V : X → Type}

variable [Fintype X] [DecidableEq X] [Fintype A] [∀ j, Fintype (B j)]
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
  [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)] [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]

variable {M N P : Mat (System A B R)} {a b : ℝ}

lemma Close.refl (M : Mat (System A B R)) : Close M M 0 :=
  ⟨rfl,fun _ _ => rfl,fun _ _ => by simp⟩

lemma Close.mono (h : Close M N a) (hab : a ≤ b) : Close M N b :=
  ⟨h.1,h.2.1,fun _ ht => (h.2.2 _ ht).trans hab⟩

lemma Close.trans (h : Close M N a) (g : Close N P b) : Close M P (a+b) := by
  refine ⟨g.1.trans h.1,fun j i => (g.2.1 j i).trans (h.2.1 j i),fun T ht => ?_⟩
  exact (abs_sub_le _ (readout T N) _).trans (add_le_add (h.2.2 T ht) (g.2.2 T ht))

lemma closed (M : Mat (System A B R)) (a : ℝ) :
    IsClosed {N : Mat (System A B R) | Close M N a} := by
  simp only [Close,Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_eq (continuous_reduce _) continuous_const).inter
    ((isClosed_iInter fun j => isClosed_iInter fun i => ?_).inter
      (isClosed_iInter fun T => isClosed_iInter fun _ => ?_))
  · exact isClosed_eq ((continuous_reduce _).comp (continuous_reduce _)) continuous_const
  exact isClosed_le (continuous_const.sub (continuous_readout T)).abs continuous_const

lemma closed_flags (M : Mat (System A B R)) (a : ℝ) :
    IsClosed {N : Mat (System A (Flagged B) R) | Close M (Sites.remove N) a} := by
  have h : Continuous (Sites.remove (A := A) (B := B) (S := R)) := by
    apply continuous_matrix
    intro i j
    simp only [Sites.remove_apply]
    exact continuous_finsetSum _ fun _ _ => continuous_id.matrix_elem _ _
  exact (closed M a).preimage h

end LogRank.PPT.Multi
