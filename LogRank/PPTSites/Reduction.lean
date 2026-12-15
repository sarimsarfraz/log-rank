module
public import LogRank.PPTSites.Density

/-! An arbitrary tensor decomposition, with a retained register and an omitted register. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


def reduce (e : B × C ≃ A) (M : Mat A) : Mat B :=
  ∑ c : C, M.submatrix (fun b => e (b,c)) (fun b => e (b,c))

omit [Fintype A] [Fintype B] in
lemma reduce_apply (e : B × C ≃ A) (M : Mat A) (i j : B) :
    reduce e M i j = ∑ c, M (e (i,c)) (e (j,c)) := by
  simp only [reduce,Matrix.sum_apply,submatrix_apply]

omit [Fintype A] [Fintype B] in
lemma continuous_reduce (e : B × C ≃ A) : Continuous (reduce e) := by
  apply continuous_matrix
  intro i j
  simp only [reduce_apply]
  exact continuous_finsetSum _ fun _ _ => continuous_id.matrix_elem _ _

omit [Fintype A] [Fintype B] in
lemma reduce_add (e : B × C ≃ A) (M N : Mat A) :
    reduce e (M+N) = reduce e M + reduce e N := by
  ext
  simp only [reduce_apply,Matrix.add_apply,sum_add_distrib]

omit [Fintype A] [Fintype B] in
lemma reduce_smul (e : B × C ≃ A) (a : ℝ) (M : Mat A) :
    reduce e (a • M) = a • reduce e M := by
  ext
  simp only [reduce_apply,Matrix.smul_apply,Finset.smul_sum]

namespace State

def retain (G : State A) (e : B × C ≃ A) : State B := (G.pull e).leftMarg

lemma retain_A (G : State A) (e : B × C ≃ A) : (G.retain e).A = reduce e G.A := rfl

lemma retain_apply (G : State A) (e : B × C ≃ A) (i j : B) :
    (G.retain e).A i j = ∑ c, G.A (e (i,c)) (e (j,c)) := reduce_apply _ _ _ _

lemma retain_posDef {G : State A} (hg : G.A.PosDef) (e : B × C ≃ A) :
    (G.retain e).A.PosDef := leftMarg_posDef (pull_posDef hg _)

def compose (e : B × C ≃ A) (f : D × I ≃ B) : D × (I × C) ≃ A :=
  ((Equiv.prodAssoc D I C).symm.trans (f.prodCongr (Equiv.refl C))).trans e

lemma retain_retain (G : State A) (e : B × C ≃ A) (f : D × I ≃ B) :
    (G.retain e).retain f = G.retain (compose e f) := by
  apply State.ext
  ext i j
  simp only [retain_apply,Fintype.sum_prod_type]
  rfl

lemma retain_pull (G : State A) (e : B ≃ A) (f : C × D ≃ B) :
    (G.pull e).retain f = G.retain (f.trans e) := by
  rw [retain,pull_pull]
  rfl

lemma pull_retain (G : State A) (e : B × C ≃ A) (f : D ≃ B) :
    (G.retain e).pull f = G.retain ((f.prodCongr (Equiv.refl C)).trans e) := by
  apply State.ext
  ext i j
  rw [pull_apply,retain_apply,retain_apply]
  rfl

end State

end LogRank.PPT
