module
public import LogRank.PPTMulti.Main
public import LogRank.PPTMulti.Center

/-! Several groups with arbitrary lengths, in outcome probabilities. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Multi
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real Sites Sample Mirror

variable {X A : Type} {B S R U V : X → Type}

variable [Fintype X] [DecidableEq X] [Fintype A] [∀ j, Fintype (B j)]
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
  [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)] [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]

variable [DecidableEq A] [∀ j, DecidableEq (B j)]

/-- In each product of the mixture, every retained copy from group j
carries the same state. Both outcomes obey all partial transpose tests. -/
theorem measurement [∀ j, Nonempty (R j)] (G : State (System A B S)) (hs : Symmetric G)
    (e : Picks R S) :
    ∃ W : State (System A B R), W.A ∈ convexHull ℝ (powers A B R) ∧
      W.leftMarg = G.leftMarg ∧
      (∀ j (i : R j), (Sites.one W j i).rightMarg = (Sites.one G j (e j i)).rightMarg) ∧
      ∀ E : Mat (System A B R), Measurement E →
        |(E * (marginal G e).A).trace.re - (E * W.A).trace.re| ≤
          16 * √(budget A B R * fraction R S) := by
  obtain ⟨W,hW,h⟩ := approximation G hs e
  refine ⟨W,hW,(State.ext h.1).trans (marginal_left G e),fun j i => ?_,fun E he => ?_⟩
  · rw [← one_marginal]
    exact State.ext (h.2.1 j i)
  exact (probability (M := marginal G e) (N := W) h he).trans_eq (by ring)

end LogRank.PPT.Multi
