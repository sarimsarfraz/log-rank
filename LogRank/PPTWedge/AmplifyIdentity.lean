module
public import LogRank.PPTWedge.AmplifyCondition

/-! Reindexing grouped tensor products and evaluating one positive product term. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J]

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
lemma paired_factor (P : Mat A) (Q : Mat B) (R : Mat C) (S : Mat D) :
    paired (P ⊗ₖ Q) (R ⊗ₖ S) = (P ⊗ₖ R) ⊗ₖ (Q ⊗ₖ S) := by
  ext
  exact mul_mul_mul_comm _ _ _ _

lemma paired_product (M P : Mat (A × B)) (N Q : Mat (C × D)) :
    paired M N * paired P Q = paired (M * P) (N * Q) := by
  rw [paired, paired, submatrix_mul_equiv, ← mul_kronecker_mul]
  rfl

omit [Fintype C] [Fintype D] in
lemma paired_partial (X : Mat (A × C)) (Y : Mat (B × D)) :
    dropFirst (paired X Y) = dropFirst X ⊗ₖ dropFirst Y := by
  ext ⟨c,d⟩ ⟨g,h⟩
  rw [kronecker_apply, dropFirst_apply, dropFirst_apply, dropFirst_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rfl

lemma trace_paired (M : Mat (A × B)) (N : Mat (C × D)) (X : Mat (A × C)) (Y : Mat (B × D)) :
    (paired M N * (X ⊗ₖ Y)).trace = ((M ⊗ₖ N) * paired X Y).trace := by
  let e := regroup A B C D
  have he : (X ⊗ₖ Y) = (paired X Y).submatrix e e := by ext; rfl
  rw [he, paired, submatrix_mul_equiv, trace_reorder]

variable [DecidableEq C] [DecidableEq D]

lemma paired_condition (P : Mat A) (Q : Mat B) (N : Mat (C × D))
    (α : State (A × C)) (β : State (B × D)) :
    (paired (P ⊗ₖ Q) N * (α.A ⊗ₖ β.A)).trace =
      (N * (condMat P α ⊗ₖ condMat Q β)).trace := by
  have he : (P ⊗ₖ Q) ⊗ₖ N = ((1 : Mat (A × B)) ⊗ₖ N) *
      ((P ⊗ₖ Q) ⊗ₖ (1 : Mat (C × D))) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hf : ((P ⊗ₖ Q) ⊗ₖ (1 : Mat (C × D))) =
      paired (P ⊗ₖ (1 : Mat C)) (Q ⊗ₖ (1 : Mat D)) := by
    rw [paired_factor, one_kronecker_one]
  rw [trace_paired, he, Matrix.mul_assoc, hf, paired_product, ← dropFirst_score, paired_partial]
  rfl

lemma conditioned_trace (P : Mat A) (Q : Mat B) (α : State (A × C)) (β : State (B × D))
    (hp : P.PosSemidef) :
    (condMat P α).trace.re * (condMat Q β).trace.re =
      score (P ⊗ₖ Q) α.leftMarg β.leftMarg := by
  have he : (condMat P α).trace.im = 0 := (Complex.nonneg_iff.mp (cond_psd hp α).trace_nonneg).2.symm
  rw [score, ← mul_kronecker_mul, trace_kronecker, ← cond_trace, ← cond_trace,
    Complex.mul_re, he, zero_mul, sub_zero]

end LogRank.PPT.Wedge
