module
public import LogRank.PPTSpec

/-! Reindexing a finite-dimensional state and taking either of two marginals. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


namespace State

lemma ext {G H : State A} (e : G.A = H.A) : G = H := by
  cases G
  cases H
  congr

lemma nonempty (G : State A) : Nonempty A := by
  by_contra! h
  have he := G.tr
  simp [trace] at he

def pull (G : State A) (e : B ≃ A) : State B where
  A := G.A.submatrix e e
  psd := G.psd.submatrix _
  tr := by
    rw [← G.tr,trace,trace]
    exact Equiv.sum_comp e (fun i => G.A i i)

lemma pull_apply (G : State A) (e : B ≃ A) (i j : B) :
    (G.pull e).A i j = G.A (e i) (e j) := rfl

lemma pull_refl (G : State A) : G.pull (Equiv.refl _) = G := ext rfl

lemma pull_pull (G : State A) (e : B ≃ A) (f : C ≃ B) :
    (G.pull e).pull f = G.pull (f.trans e) := ext rfl

def leftMarg (G : State (A × B)) : State A where
  A := ∑ b : B, G.A.submatrix (fun i => (i,b)) (fun j => (j,b))
  psd := posSemidef_sum _ fun _ _ => G.psd.submatrix _
  tr := by
    rw [← G.tr]
    simp only [trace,diag_apply,Matrix.sum_apply,submatrix_apply,Fintype.sum_prod_type]

lemma leftMarg_apply (G : State (A × B)) (i j : A) :
    G.leftMarg.A i j = ∑ b : B, G.A (i,b) (j,b) := by
  simp only [leftMarg,Matrix.sum_apply,submatrix_apply]

def rightMarg (G : State (A × B)) : State B :=
  (G.pull (Equiv.prodComm B A)).leftMarg

lemma rightMarg_apply (G : State (A × B)) (i j : B) :
    G.rightMarg.A i j = ∑ a : A, G.A (a,i) (a,j) := by
  rw [rightMarg,leftMarg_apply]
  rfl

end State

end LogRank.PPT
