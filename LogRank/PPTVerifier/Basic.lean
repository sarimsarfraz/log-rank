module
public import LogRank.PPTMulti.Spec
public import LogRank.PPTSites.Tensor

/-! One proof per group, repeated slots, and a uniformly chosen address in each group. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Verifier
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {X : Type} {B : X → Type} {t : ℕ}

abbrev Single (X : Type) := fun _ : X => Unit
abbrev Many (X : Type) (t : ℕ) := fun _ : X => Fin (2^t)
abbrev Proofs (B : X → Type) := System Unit B (Single X)
abbrev Slots (B : X → Type) (t : ℕ) := System Unit B (Many X t)
abbrev Coins (X : Type) (t : ℕ) := X → Fin t → Bool

/-- The low-order bit has index zero. -/
def address (t : ℕ) : (Fin t → Bool) ≃ Fin (2^t) :=
  ((Equiv.refl (Fin t)).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

lemma address_val (z : Fin t → Bool) :
    (address t z).val = ∑ i, (if z i then 1 else 0) * 2^i.val := by
  rw [address,Equiv.trans_apply,finFunctionFinEquiv_apply]
  refine sum_congr rfl fun i _ => ?_
  change (finTwoEquiv.symm (z i)).val * _ = _
  cases z i <;> rfl

def pick (X : Type) (t : ℕ) : Coins X t ≃ Picks (Single X) (Many X t) where
  toFun z j := ⟨fun _ => address t (z j),fun _ _ _ => Subsingleton.elim _ _⟩
  invFun e j := (address t).symm (e j ())
  left_inv z := funext fun j => (address t).symm_apply_apply (z j)
  right_inv e := funext fun j => Function.Embedding.ext fun _ =>
    (address t).apply_symm_apply (e j ())

lemma pick_apply (z : Coins X t) (j : X) : pick X t z j () = address t (z j) := rfl

def emptyRegister : State Unit where
  A := 1
  psd := PosSemidef.one
  tr := by simp

lemma unique (α : State Unit) : α = emptyRegister := by
  apply State.ext
  ext i j
  cases i
  cases j
  simpa [trace,emptyRegister] using α.tr

variable [Fintype X] [DecidableEq X] [∀ j, Fintype (B j)]

def product (β : ∀ j, State (B j)) : State (Proofs B) :=
  productState (Single X) emptyRegister β

def repeatProof (t : ℕ) (β : ∀ j, State (B j)) : State (Slots B t) :=
  productState (Many X t) emptyRegister β

def select (G : State (Slots B t)) (z : Coins X t) : State (Proofs B) :=
  marginal G (pick X t z)

/-- The verifier discards every unchosen slot, then runs the original measurement. -/
def accept (M : Mat (Proofs B)) (G : State (Slots B t)) : ℝ :=
  (equiprobable (Coins X t)).E (fun z => readout M (select G z).A)

variable [∀ j, DecidableEq (B j)]

/-- Both outcomes have positive partial transpose for every choice of proofs. -/
def Measurement (M : Mat (Proofs B)) : Prop :=
  ∀ z : Mask (Single X),
    (partialTranspose z M).PosSemidef ∧ (partialTranspose z (1-M)).PosSemidef

end LogRank.PPT.Verifier
