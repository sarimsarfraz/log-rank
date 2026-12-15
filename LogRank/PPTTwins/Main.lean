module
public import LogRank.PPTTwins.Marginal
public import LogRank.PPTTwins.Cut

/-! Reflection controls each mixed choice of copies in terms of conditional mutual information. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Twin
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {A X I J : Type} {B R S : X → Type}

variable [Fintype A] [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [∀ j, Fintype (B j)] [∀ j, Fintype (R j)]
    [∀ j, DecidableEq (R j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]

variable {G : State (System A (Flagged B) S)}
    {P : State (System A (Flagged B) S × System A (Flagged B) S)}

variable [DecidableEq A] [∀ j, DecidableEq (B j)]

theorem score (h : Reflects G P) (e : Picks R S) (b : Bits R)
    {u : I × J ≃ System A (Flagged B) R} (hu : Matches b u)
    {T : Mat (System A B R)} (ht : FullTest T) :
    |readout (Sites.lift T) (marginal G e).A -
      readout (Sites.lift T) (marginal (double P) (tag e b)).A| ≤
      √(2 * conditional G ((u.prodCongr (Equiv.refl _)).trans (Sites.split A _ e))) := by
  have hm := h.2.2 (splitCut e u) _ ((Sites.lift_test ht).test hu)
  let H := (P.retain (crossed (splitCut e u))).pull u.symm
  have hx : cross (splitCut e u) P.A = H.A.submatrix u u := by
    rw [cross_retain]
    ext
    simp only [H,submatrix_apply,State.pull_apply,Equiv.symm_apply_apply]
  have ho : original (splitCut e u) G.A = (marginal G e).A.submatrix u u := by
    ext i j
    rw [submatrix_apply,marginal_apply]
    rfl
  rw [ho,score_reindex,hx,cut_score hu] at hm
  rw [swap e b hu]
  exact hm

end LogRank.PPT.Twin
