module
public import LogRank.PPTFlags.Mask
public import LogRank.PPTSites.Products
public import LogRank.PPTSample.Basic

/-! Several symmetric extensions and a common finite mixture of repeated product states. -/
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

def budget (A : Type) (B R : X → Type) [Fintype A] [∀ j, Fintype (B j)]
    [∀ j, Fintype (R j)] :=
  log (Fintype.card A:ℝ) + ∑ j, (Fintype.card (R j):ℝ) * log (2 * Fintype.card (B j):ℝ)

def fraction (R S : X → Type) [∀ j, Fintype (R j)] [∀ j, Fintype (S j)] :=
  ∑ j, (Fintype.card (R j):ℝ) / Fintype.card (S j)

/-- Matrices along the iteration may store flags that still have to be removed. -/
def Close (M N : Mat (System A B R)) (ε : ℝ) : Prop :=
  reduce (Equiv.refl (System A B R)) N = reduce (Equiv.refl (System A B R)) M ∧
  (∀ j (i : R j),
    reduce (Equiv.prodComm (B j) A) (reduce (Sites.atSite A B j i) N) =
    reduce (Equiv.prodComm (B j) A) (reduce (Sites.atSite A B j i) M)) ∧
  ∀ T : Mat (System A B R), FullTest T → |readout T M - readout T N| ≤ ε

/-- One mixture preserves every one-site marginal and works against every
fully PPT test. All retained sites of one group have identical local states
in each product term. -/
def Approximation (C : ℝ) : Prop :=
  ∀ {A X : Type} {B R S : X → Type} [Fintype A] [Fintype X] [DecidableEq X]
    [∀ j, Fintype (B j)] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)] [∀ j, Nonempty (R j)]
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    (G : State (System A B S)), Symmetric G → ∀ e : Picks R S,
    ∃ W : State (System A B R), W.A ∈ convexHull ℝ (powers A B R) ∧
      Close (marginal G e).A W.A (C * √(budget A B R * fraction R S))

end LogRank.PPT.Multi
