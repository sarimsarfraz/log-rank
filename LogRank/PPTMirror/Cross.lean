module
public import LogRank.PPTMirror.Pure

/-! Reading the reflected measurement from a vectorized square root. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Mirror
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Reflection

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable (G : State X) (e : (I × J) × K ≃ X)

/-- Keep I from the first copy and J from the second, masking all other registers. -/
def crossed : (I × J) × ((J × K) × (I × K)) ≃ X × X :=
  (Equiv.prodProdProdComm I J (J × K) (I × K)).trans
    ((first e).prodCongr (second e))

omit [Fintype X] in
lemma cross_eq (M : Mat (X × X)) : cross e M = reduce (crossed e) M := by
  ext a b
  rw [reduce_apply,Fintype.sum_prod_type]
  rfl

lemma cross_retain (R : State (X × X)) : cross e R.A = (R.retain (crossed e)).A :=
  cross_eq e R.A

variable [DecidableEq X]

lemma hs_right (z : ℂ) (a b : I × J) :
    hs (rightA G (erase (first e)) (erase (second e)) z a) (rightA G (erase (first e)) (erase (second e)) z b) =
      cross e (purify (G.cp (conj z))) a b := by
  rw [hs_eq,← G.cp_adj]
  simp only [rightA,erase_left,erase_right,cross,of_apply,pure_apply,conjTranspose_apply,
    Complex.star_def,starRingEnd_self_apply]

lemma reference_eq (z : ℂ) (T : Mat (I × J)) :
    reference G (erase (first e)) (erase (second e)) T z =
      readout (pt T) (cross e (purify (G.cp (conj z)))) := by
  unfold reference pairing
  rw [sum_comm]
  simp only [hs_right,transpose_apply,readout,trace,diag_apply,Matrix.mul_apply]

end LogRank.PPT.Mirror
