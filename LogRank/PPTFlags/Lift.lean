module
public import LogRank.PPTFlags.Tagging

/-! A flag on every site converts partial transpose into a bit flip. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sites
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X A I J : Type} {B S R : X → Type}

def separate (A : Type) (B S : X → Type) :
    System A (Flagged B) S ≃ Mask S × System A B S :=
  (unwrap A B S).trans (Equiv.prodComm _ _)

def lift (T : Mat (System A B S)) : Mat (System A (Flagged B) S) :=
  (blocks (fun z => partialTranspose z T)).submatrix (separate A B S) (separate A B S)

lemma lift_apply (T : Mat (System A B S)) (x y : System A (Flagged B) S) :
    lift T x y = if bits x = bits y
      then partialTranspose (bits x) T (data x) (data y) else 0 := rfl

lemma pt_lift (z : Mask S) (T : Mat (System A B S)) :
    partialTranspose z (lift T) = (lift T).submatrix (flip A B z) (flip A B z) := by
  ext x y
  change lift T (mix z x y) (mix z y x) = _
  rw [submatrix_apply,lift_apply,lift_apply,bits_mix_eq,bits_flip_eq]
  by_cases h : bits x = bits y
  · rw [ite_eq_left h,ite_eq_left h,
      data_mix,data_mix,bits_mix h,bits_flip,data_flip,data_flip,← pt_comp]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]

variable [Fintype A] [Fintype I] [Fintype J] [Fintype X] [DecidableEq X]
  [∀ j, Fintype (B j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]

lemma lift_test {T : Mat (System A B S)} (h : FullTest T) : FullTest (lift T) := by
  have hh := blocks_hermitian fun z : Mask S => pt_hermitian z h.1
  have hc := blocks_contract h.2
  refine ⟨hh.submatrix (separate A B S),fun z => ?_⟩
  rw [pt_lift]
  exact (hc.submatrix (separate A B S)).submatrix _

lemma flip_score (z : Mask S) (T : Mat (System A B S)) (M : Mat (System A (Flagged B) S)) :
    Mirror.readout (lift T) (M.submatrix (flip A B z) (flip A B z)) =
      Mirror.readout (partialTranspose z (lift T)) M := by
  have he : (M.submatrix (flip A B z) (flip A B z)).submatrix (flip A B z) (flip A B z) = M := by
    ext
    simp only [submatrix_apply,flip_flip]
  rw [pt_lift,← score_reindex (flip A B z) (lift T) _,he]

lemma cut_score {z : Mask S} {e : I × J ≃ System A (Flagged B) S}
    (he : Matches z e) (T : Mat (System A B S)) (M : Mat (System A (Flagged B) S)) :
    Mirror.readout (PPT.pt ((lift T).submatrix e e)) (M.submatrix e e) =
      Mirror.readout (lift T) (M.submatrix (flip A B z) (flip A B z)) := by
  rw [he.pt,score_reindex,flip_score]

end LogRank.PPT.Sites

