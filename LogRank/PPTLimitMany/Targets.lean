module
public import LogRank.PPTLimitMany.Mixture

/-! Continuous target marginals, with an arbitrary default for a group retaining no sites. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open scoped MatrixOrder

namespace Correction
open Sites

variable {A X : Type} {B R S : X → Type}
    [Fintype A] [Fintype X] [DecidableEq X] [∀ j, Fintype (B j)]
    [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]

variable {Y : Type} [Fintype Y] (μ : Law Y) (α : Y → State A) (β : ∀ j, Y → State (B j))

def head (M : Mat (System A B R)) : Mat A :=
  reduce (Equiv.refl _) M

def site (j : X) (s : R j) (M : Mat (System A B R)) : Mat (B j) :=
  reduce (Equiv.prodComm (B j) A) (reduce (atSite A B j s) M)

/-- An empty group places no restriction on the replacement. -/
def target (j : X) (M : Mat (System A B R)) : Mat (B j) :=
  if h : Nonempty (R j) then site j (Classical.choice h) M else (mean μ (β j)).A

omit [Fintype A] in
lemma continuous_head : Continuous (head : Mat (System A B R) → Mat A) :=
  continuous_reduce _

lemma continuous_target (j : X) :
    Continuous (target μ β j : Mat (System A B R) → Mat (B j)) := by
  unfold target
  split
  · exact (continuous_reduce _).comp (continuous_reduce _)
  · exact continuous_const

lemma head_apply (H : State (System A B R)) : head H.A = H.leftMarg.A := rfl

lemma site_apply (H : State (System A B R)) (j : X) (s : R j) :
    site j s H.A = (Sites.one H j s).rightMarg.A := rfl

lemma target_mem (H : State (System A B R)) (j : X) :
    target μ β j H.A ∈ densities (B j) := by
  rw [target]
  split
  · rw [site_apply]
    exact State.mem _
  · exact State.mem _

lemma head_family : head (family μ α β R).A = (mean μ α).A := by
  rw [head_apply,family_left]

lemma target_family (j : X) : target μ β j (family μ α β R).A = (mean μ (β j)).A := by
  rw [target]
  split
  · rw [site_apply,family_right]
  · rfl

lemma target_symmetric {H : State (System A B R)} (h : Symmetric H) (j : X) (s : R j) :
    target μ β j H.A = (Sites.one H j s).rightMarg.A := by
  rw [target,dite_eq_left (show Nonempty (R j) from ⟨s⟩),site_apply,h.one j _ s]

end Correction

end LogRank.PPT
