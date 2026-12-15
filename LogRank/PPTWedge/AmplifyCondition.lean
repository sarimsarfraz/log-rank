module
public import LogRank.PPTWedge.Spec
public import LogRank.PPTMessage.Repeat
public import Mathlib.Analysis.Matrix.Order

/-!
# Conditioning a bipartite state by a positive operator

We work with unnormalized conditional matrices. Thus zero-probability
outcomes need no chosen replacement state.
-/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J]

def dropFirst (X : Mat (A × B)) : Mat B :=
  ∑ a, X.submatrix (fun b => (a,b)) (fun b => (a,b))

omit [Fintype B] in
lemma dropFirst_apply (X : Mat (A × B)) (x y : B) : dropFirst X x y = ∑ a, X (a,x) (a,y) := by
  simp only [dropFirst, Matrix.sum_apply, submatrix_apply]

omit [Fintype B] in
lemma dropFirst_psd {X : Mat (A × B)} (h : X.PosSemidef) : (dropFirst X).PosSemidef :=
  posSemidef_sum _ fun _ _ => h.submatrix _

lemma dropFirst_trace (X : Mat (A × B)) : (dropFirst X).trace = X.trace := by
  rw [trace, trace, Fintype.sum_prod_type]
  simp only [diag_apply, dropFirst_apply]
  exact sum_comm

lemma dropFirst_score [DecidableEq A] (X : Mat (A × B)) (M : Mat B) :
    (M * dropFirst X).trace = (((1 : Mat A) ⊗ₖ M) * X).trace := by
  simp only [trace, diag_apply, Matrix.mul_apply, dropFirst_apply, Fintype.sum_prod_type,
    kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true,
    Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable [DecidableEq B]

lemma slide (P : Mat A) (X : Mat (A × B)) :
    dropFirst ((P ⊗ₖ (1 : Mat B)) * X) = dropFirst (X * (P ⊗ₖ (1 : Mat B))) := by
  ext b d
  simp only [dropFirst_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

def condMat (P : Mat A) (ρ : State (A × B)) : Mat B := dropFirst ((P ⊗ₖ (1 : Mat B)) * ρ.A)

lemma cond_trace (P : Mat A) (ρ : State (A × B)) : (condMat P ρ).trace = (P * ρ.leftMarg.A).trace := by
  rw [condMat, dropFirst_trace]
  simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true, State.leftMarg_apply, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_comm

open scoped MatrixOrder in
lemma cond_psd {P : Mat A} (h : P.PosSemidef) (ρ : State (A × B)) :
    (condMat P ρ).PosSemidef := by
  let R := CFC.sqrt P
  have hr : Rᴴ * R = P := by
    rw [(show R.PosSemidef from (CFC.sqrt_nonneg _).posSemidef).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self P h.nonneg
  rw [condMat, ← hr]
  have he : (Rᴴ * R) ⊗ₖ (1 : Mat B) = (Rᴴ ⊗ₖ (1 : Mat B)) * (R ⊗ₖ (1 : Mat B)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [he, Matrix.mul_assoc, slide]
  apply dropFirst_psd
  simpa only [conjTranspose_kronecker, conjTranspose_one] using
    ρ.psd.mul_mul_conjTranspose_same (R ⊗ₖ (1 : Mat B))

end LogRank.PPT.Wedge
