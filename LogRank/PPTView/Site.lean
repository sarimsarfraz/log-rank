module
public import LogRank.PPTView.Range
public import LogRank.PPTSites.Symmetrize

/-! Deleting a single site gives a difference of potentials. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Mirror
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real

variable {A B C D I J K X S R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype K] [Fintype X] [Fintype S] [Fintype R]

variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq I]
  [DecidableEq J] [DecidableEq K] [DecidableEq X] [DecidableEq S] [DecidableEq R]

open Site

variable (G : State (A × (S → B)))

lemma conditional_site (i : S) :
    conditional G (atSite A B i) = potential G - potential (drop G i) := by
  let e := atSite A B i
  have hl : (G.pull (first e)).rightMarg = G.rightMarg.pull (Equiv.funSplitAt i B).symm := by
    apply State.ext
    ext
    simp only [State.rightMarg_apply,State.pull_apply]
    rfl
  have hr : (G.pull (second e)).rightMarg = drop G i := by
    apply State.ext
    ext
    simp only [State.rightMarg_apply,State.pull_apply,drop,State.retain_apply]
    rfl
  change conditional G e = _
  rw [conditional,← second_right e,hl,hr,State.pull_entropy,potential,potential]
  ring

omit [DecidableEq A] [DecidableEq B] in
lemma marginal_equiv (e : R ≃ S) :
    marginal G e.toEmbedding =
      G.pull ((Equiv.refl A).prodCongr (e.arrowCongr (Equiv.refl B))) := by
  let f := (Equiv.refl A).prodCongr (e.arrowCongr (Equiv.refl B))
  let g := (Equiv.prodUnique (A × (R → B)) Unit).trans f
  have h : G.retain g = G.pull f := by
    apply State.ext
    ext
    rw [State.retain_apply,Fintype.sum_unique]
    rfl
  refine Eq.trans ?_ h
  apply G.retain_congr
  · exact fun _ => rfl
  intro x y
  refine iff_of_true ?_ (Subsingleton.elim _ _)
  funext s
  exact (s.property (e.surjective s.val)).elim

lemma potential_equiv (e : R ≃ S) : potential (marginal G e.toEmbedding) = potential G := by
  rw [marginal_equiv,potential,potential,State.pull_entropy]
  have h : (G.pull ((Equiv.refl A).prodCongr (e.arrowCongr (Equiv.refl B)))).rightMarg =
      G.rightMarg.pull (e.arrowCongr (Equiv.refl B)) := by
    apply State.ext
    ext
    simp only [State.rightMarg_apply,State.pull_apply]
    rfl
  rw [h,State.pull_entropy]

end LogRank.PPT.Mirror
