module
public import LogRank.PPTVerifier.Basic
public import LogRank.PPTFlags.Operations
public import Mathlib.Analysis.Matrix.Order

/-! A two-outcome measurement on selected coordinates induces a two-outcome measurement on the complete state. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Verifier
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {X : Type} {B : X → Type} {t : ℕ}

variable {I J K : Type} [DecidableEq K]

def inflate (e : I × K ≃ J) (M : Mat I) : Mat J :=
  (M ⊗ₖ (1 : Mat K)).submatrix e.symm e.symm

lemma inflate_complement [DecidableEq I] [DecidableEq J] (e : I × K ≃ J) (M : Mat I) :
    inflate e (1-M) = 1 - inflate e M := by
  have hu : inflate e (1 : Mat I) = 1 := by
    rw [inflate,one_kronecker_one]
    ext x y
    simp [Matrix.one_apply]
  rw [← hu]
  ext x y
  simp only [inflate,submatrix_apply,kroneckerMap_apply,Matrix.sub_apply,sub_mul]

lemma inflate_pos (e : I × K ≃ J) {M : Mat I} (h : M.PosSemidef) : (inflate e M).PosSemidef :=
  (h.kronecker PosSemidef.one).submatrix _

variable [Fintype I] [Fintype J] [Fintype K]

lemma inflate_score (e : I × K ≃ J) (M : Mat I) (G : State J) :
    readout (inflate e M) G.A = readout M (G.retain e).A := by
  have he : (inflate e M).submatrix e e = M ⊗ₖ (1 : Mat K) := by
    ext
    simp [inflate]
  rw [← score_reindex e,he]
  unfold readout
  congr 1
  simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,
    Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,
    ite_true,submatrix_apply,State.retain_apply,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_comm

end LogRank.PPT.Verifier
