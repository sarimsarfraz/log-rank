module
public import LogRank.PPTFlags.Lift

/-! All flag-diagonal blocks contribute through their own partial transpose. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sites
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X A I J : Type} {B S R : X → Type}

variable [Fintype A] [Fintype I] [Fintype J] [Fintype X] [DecidableEq X]
  [∀ j, Fintype (B j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]

def remove : Mat (System A (Flagged B) S) →ₗ[ℝ] Mat (System A B S) where
  toFun M := ∑ z : Mask S, partialTranspose z (M.submatrix (put z) (put z))
  map_add' M N := by
    ext x y
    simp only [Matrix.sum_apply,partialTranspose,of_apply,submatrix_apply,Matrix.add_apply,
      sum_add_distrib]
  map_smul' t M := by
    ext x y
    simp only [Matrix.sum_apply,partialTranspose,of_apply,submatrix_apply,Matrix.smul_apply,
      Finset.smul_sum,RingHom.id_apply]

omit [Fintype A] [∀ j, Fintype (B j)] in
lemma remove_apply (M : Mat (System A (Flagged B) S)) (x y : System A B S) :
    remove M x y = ∑ z : Mask S, M (put z (mix z x y)) (put z (mix z y x)) := by
  change (∑ z : Mask S, partialTranspose z (M.submatrix (put z) (put z))) x y = _
  rw [Matrix.sum_apply]
  rfl

lemma trace_blocks (T : I → Mat J) (M : Mat (I × J)) :
    (blocks T * M).trace = ∑ i, (T i * M.submatrix (Prod.mk i) (Prod.mk i)).trace := by
  simp only [trace,diag_apply,Matrix.mul_apply,blocks,of_apply,Fintype.sum_prod_type,
    ite_mul,zero_mul,← Finset.ite_sum_zero,Finset.sum_ite_eq,mem_univ,ite_true,submatrix_apply]

lemma remove_pairing (T : Mat (System A B S)) (M : Mat (System A (Flagged B) S)) :
    (T * remove M).trace = (lift T * M).trace := by
  let e := (separate A B S).symm
  have he : (lift T).submatrix e e = blocks (fun z => partialTranspose z T) := rfl
  rw [← trace_reorder e (lift T * _),← submatrix_mul_equiv _ _ e e e,he,trace_blocks]
  change (T * (∑ z : Mask S, partialTranspose z (M.submatrix (put z) (put z)))).trace = _
  rw [Matrix.mul_sum,trace_sum]
  exact sum_congr rfl fun z _ => (partial_pairing z T (M.submatrix (put z) (put z))).symm

lemma remove_score (T : Mat (System A B S)) (M : Mat (System A (Flagged B) S)) :
    Mirror.readout T (remove M) = Mirror.readout (lift T) M :=
  congrArg Complex.re (remove_pairing T M)

omit [Fintype A] in
lemma remove_left (M : Mat (System A (Flagged B) S)) :
    reduce (Equiv.refl (System A B S)) (remove M) = reduce (Equiv.refl _) M := by
  ext a b
  simp only [reduce_apply,Equiv.refl_apply,remove_apply]
  rw [← (unzip B S).symm.sum_comp (fun z => M (a,z) (b,z)),Fintype.sum_prod_type]
  have h (a b : A) (x : Coords B S) (z : Mask S) :
      mix z (a,x) (b,x) = (a,x) := by
    refine Prod.ext rfl ?_
    funext j s
    simp [mix]
  simp only [h]
  rfl

end LogRank.PPT.Sites

