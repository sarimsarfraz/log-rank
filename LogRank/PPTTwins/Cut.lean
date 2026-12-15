module
public import LogRank.PPTTwins.Swap

/-! Equivalence between a tagged marginal and the crossed state of the induced bipartition. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Twin
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {A X I J : Type} {B R S : X → Type}

abbrev splitCut (e : Picks R S) (u : I × J ≃ System A (Flagged B) R) :
    (I × J) × Coords (Flagged B) (Sites.Rest e) ≃ System A (Flagged B) S :=
  (u.prodCongr (Equiv.refl _)).trans (Sites.split A _ e)

variable (e : Picks R S) (b : Bits R) {u : I × J ≃ System A (Flagged B) R}

lemma mix_cut (hu : Matches b u) (x y : System A (Flagged B) R) :
    Sites.mix b x y = u ((u.symm x).1,(u.symm y).2) := by
  rw [hu,u.apply_symm_apply,u.apply_symm_apply]

lemma kept (hu : Matches b u)
    (x : System A (Flagged B) S × System A (Flagged B) S) :
    pick (tag e b) ((joined A B S).symm x).1 =
      Sites.flip A B b (u (((crossed (splitCut e u)).symm x).1)) := by
  rw [chosen,mix_cut b hu]
  rfl

lemma discarded (hu : Matches b u)
    (x y : System A (Flagged B) S × System A (Flagged B) S) :
    (extra (tag e b) ((joined A B S).symm x).1,x.2.1) =
      (extra (tag e b) ((joined A B S).symm y).1,y.2.1) ↔
      ((crossed (splitCut e u)).symm x).2 = ((crossed (splitCut e u)).symm y).2 := by
  rw [omitted,mix_cut b hu,mix_cut b hu,u.injective.eq_iff]
  change (_ = _ ∧ _ = _ ∧ _ = _) ↔
    (((u.symm (pick e x.1)).2,extra e x.1),(u.symm (pick e x.2)).1,extra e x.2) =
      (((u.symm (pick e y.1)).2,extra e y.1),(u.symm (pick e y.2)).1,extra e y.2)
  simp only [Prod.mk.injEq]
  exact ⟨fun h => ⟨⟨h.1.2,h.2.1⟩,h.1.1,h.2.2⟩,
    fun h => ⟨⟨h.2.1,h.1.1⟩,h.1.2,h.2.2⟩⟩

variable [Fintype A] [Fintype X] [DecidableEq X] [Fintype I]
    [Fintype J] [∀ j, Fintype (B j)] [∀ j, Fintype (R j)]
    [∀ j, DecidableEq (R j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]

theorem swap (hu : Matches b u) (P : State (System A (Flagged B) S × System A (Flagged B) S)) :
    marginal (double P) (tag e b) =
    ((P.retain (crossed (splitCut e u))).pull u.symm).pull (Sites.flip A B b) := by
  rw [marginal,double,State.retain_retain,State.pull_pull,State.pull_retain]
  exact P.retain_congr (kept e b hu) (discarded e b hu)

end LogRank.PPT.Twin
