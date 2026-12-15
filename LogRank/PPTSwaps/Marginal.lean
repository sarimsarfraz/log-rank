module
public import LogRank.PPTTwins.Main

/-! The physical marginals are unchanged by symmetrizing the doubled system. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Swaps
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {A X I J : Type} {B R S : X → Type}

lemma right_mean {Y : Type} [Fintype Y] [Fintype A] [Fintype I] (μ : Law Y)
    (M : Y → State (A × Flags.Site I)) (N : Mat I)
    (h : ∀ y, Flags.remove (M y).rightMarg.A = N) :
    Flags.remove (mean μ M).rightMarg.A = N := by
  change Flags.remove ((mean μ M).retain (Equiv.prodComm (Flags.Site I) A)).A = N
  rw [mean_retain]
  change Flags.remove (∑ y, μ y • (M y).rightMarg.A) = N
  simp only [map_sum,map_smul,h,← Finset.sum_smul,μ.total,one_smul]

variable [Fintype A] [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [∀ j, Fintype (B j)] [∀ j, Fintype (R j)]
    [∀ j, DecidableEq (R j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]

variable {G : State (System A (Flagged B) S)}
    {P : State (System A (Flagged B) S × System A (Flagged B) S)}

variable [DecidableEq A] [∀ j, DecidableEq (B j)]

theorem left (h : Reflects G P) :
    (symmetrize (Twin.double P)).leftMarg = G.leftMarg := by
  rw [symmetrize_left,Twin.left h]

theorem right (hs : Symmetric G) (h : Reflects G P) (j : X) (i : Twins S j) (t : S j) :
    Flags.remove (one (symmetrize (Twin.double P)) j i).rightMarg.A =
      Flags.remove (one G j t).rightMarg.A := by
  have hh (s : S j) (b : Bool) : Flags.remove (one (Twin.double P) j (side s b)).rightMarg.A =
      Flags.remove (one G j t).rightMarg.A := by
    rw [Twin.right h,hs.one j s t]
  rw [one_average]
  refine right_mean _ _ _ (fun σ => ?_)
  cases (σ j).symm i with
  | inl s => exact hh s false
  | inr s => exact hh s true

theorem right_state (hs : Symmetric G) (h : Reflects G P) (j : X) (i : Twins S j) (t : S j) :
    Flags.remove_state (one (symmetrize (Twin.double P)) j i).rightMarg =
      Flags.remove_state (one G j t).rightMarg := State.ext (right hs h j i t)

end LogRank.PPT.Swaps
