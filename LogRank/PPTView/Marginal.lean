module
public import LogRank.PPTMirror.Main

/-! Single-register marginals of the crossed measurement. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Mirror
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real

variable {A B C D I J K X S R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype K] [Fintype X] [Fintype S] [Fintype R]

variable (R : State (X × X)) (e : (I × J) × K ≃ X)

lemma cross_right :
    (R.retain (crossed e)).rightMarg = (R.rightMarg.retain e).rightMarg := by
  apply State.ext
  ext x y
  simp only [State.rightMarg_apply,State.retain_apply]
  let f := (Equiv.prodAssoc I (J × K) (I × K)).symm.trans
    (((first e).prodCongr (Equiv.refl (I × K))).trans
      ((Equiv.prodComm X (I × K)).trans (Equiv.prodAssoc I K X)))
  have he := f.sum_comp (fun t => R.A (t.2.2,e ((t.1,x),t.2.1)) (t.2.2,e ((t.1,y),t.2.1)))
  conv_lhs at he => rw [Fintype.sum_prod_type]
  conv_rhs at he => rw [Fintype.sum_prod_type]; enter [2,i]; rw [Fintype.sum_prod_type]
  exact he

lemma cross_right_transpose {G : State X} (h : R.rightMarg.A = G.Aᵀ) :
    (R.retain (crossed e)).rightMarg.A = (G.retain e).rightMarg.Aᵀ := by
  rw [cross_right]
  ext
  rw [State.rightMarg_apply,transpose_apply,State.rightMarg_apply]
  simp only [State.retain_apply,h,transpose_apply]

lemma pull_right (G : State (I × J)) (σ : Equiv.Perm J) :
    (G.pull ((Equiv.refl I).prodCongr σ)).rightMarg = G.rightMarg.pull σ := by
  apply State.ext
  ext
  simp only [State.rightMarg_apply,State.pull_apply]
  rfl

end LogRank.PPT.Mirror
