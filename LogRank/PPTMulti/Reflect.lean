module
public import LogRank.PPTMulti.Close
public import LogRank.PPTCounts.Main
public import LogRank.PPTSwaps.Main

/-! A reflected and symmetrized extension has exact one-site marginals. -/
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

def output (G : State (System A (Flagged B) S)) (e : Picks R S) :=
  Sites.remove (marginal G e).A

variable {G : State (System A (Flagged B) S)}
  {P : State (System A (Flagged B) S × System A (Flagged B) S)}

lemma output_restrict (hs : Symmetric G) (e : Picks R S) (g : Picks V S) (a : Picks R V) :
    output (marginal G g) a = output G e := by
  rw [output,marginal_comp,hs.eq _ e]
  rfl

variable [DecidableEq A] [∀ j, DecidableEq (B j)]

lemma after (hs : Symmetric G) (h : Reflects G P) (e : Picks R S)
    (f : Picks R (Twins S)) (ε : ℝ)
    (he : ∀ T : Mat (System A B R), FullTest T →
      |readout (Sites.lift T) (marginal G e).A -
        readout (Sites.lift T) (marginal (symmetrize (Twin.double P)) f).A| ≤ ε) :
    Close (output G e) (output (symmetrize (Twin.double P)) f) ε := by
  refine ⟨?_,fun j i => ?_,fun T ht => ?_⟩
  · rw [output,output,remove_left,remove_left]
    change (marginal _ _).leftMarg.A = (marginal _ _).leftMarg.A
    rw [marginal_left,marginal_left,Swaps.left h]
  · rw [output,output,remove_right,remove_right]
    change Flags.remove (Sites.one (marginal (symmetrize (Twin.double P)) f) j i).rightMarg.A =
      Flags.remove (Sites.one (marginal G e) j i).rightMarg.A
    rw [one_marginal,one_marginal,Swaps.right hs h j _ (e j i)]
  · rw [output,output,remove_score,remove_score]
    exact he T ht

theorem rough (hs : Symmetric G) (h : Reflects G P) (e : Picks R S) :
    Close (output G e)
      (output (symmetrize (Twin.double P)) (tag e (blank R))) 2 := by
  apply after hs h
  intro T ht
  have hm := (Sites.lift_test ht).contraction
  exact (abs_sub _ _).trans ((add_le_add (Bi.readout_bound hm _)
    (Bi.readout_bound hm _)).trans_eq (by norm_num))

theorem fine [∀ j, Nonempty (S j)] (hs : Symmetric G) (h : Reflects G P) (e : Picks R S)
    (D : Bits R → ℝ) (hd : Counts.Controls G D) :
    Close (output G e) (output (symmetrize (Twin.double P)) (tag e (blank R)))
      ((equiprobable (Bits R)).E D + ∑ j, (Fintype.card (R j):ℝ)^2 / Fintype.card (S j)) :=
  after hs h e _ _ fun _ ht => Swaps.score hs h e D hd ht

end LogRank.PPT.Multi
