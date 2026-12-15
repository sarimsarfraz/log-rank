module
public import LogRank.PPTSites.Reduction

/-! Two tensor decompositions agree if they keep the same coordinates and forget equivalent data. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


namespace State

lemma retain_fiber (G : State A) (e : B × C ≃ A) (i j : B) :
    (G.retain e).A i j =
    ∑ x, ∑ y, if i = (e.symm x).1 ∧ j = (e.symm y).1 ∧ (e.symm x).2 = (e.symm y).2
      then G.A x y else 0 := by
  rw [retain_apply,← Equiv.sum_comp e (fun x =>
    ∑ y, if i = (e.symm x).1 ∧ j = (e.symm y).1 ∧ (e.symm x).2 = (e.symm y).2
      then G.A x y else 0)]
  have he (x : A) :
      (∑ y, if i = (e.symm x).1 ∧ j = (e.symm y).1 ∧ (e.symm x).2 = (e.symm y).2
      then G.A x y else 0) = if i = (e.symm x).1 then G.A x (e (j,(e.symm x).2)) else 0 := by
    rw [← Equiv.sum_comp e (fun y => if i = (e.symm x).1 ∧ j = (e.symm y).1 ∧
      (e.symm x).2 = (e.symm y).2 then G.A x y else 0)]
    simp only [Fintype.sum_prod_type,Equiv.symm_apply_apply,ite_and,← Finset.ite_sum_zero,
      sum_ite_eq,mem_univ,ite_true]
  simp only [he]
  simp only [Fintype.sum_prod_type,Equiv.symm_apply_apply,← Finset.ite_sum_zero,
    sum_ite_eq,mem_univ,ite_true]

lemma retain_congr (G : State A) {e : B × C ≃ A} {f : B × D ≃ A}
    (h : ∀ x, (e.symm x).1 = (f.symm x).1)
    (hr : ∀ x y, (e.symm x).2 = (e.symm y).2 ↔ (f.symm x).2 = (f.symm y).2) :
    G.retain e = G.retain f := by
  apply State.ext
  ext i j
  rw [retain_fiber,retain_fiber]
  simp only [h,hr]

end State

end LogRank.PPT
