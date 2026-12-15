module
public import LogRank.PPTCounts.Reindex

/-! Two entropy profiles, indexed only by the number of sites from each group. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Counts
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real Sites Sample

variable {X A : Type} {B S R U V : X → Type}

variable [Fintype X] [DecidableEq X] [Fintype A] [∀ j, Fintype (B j)]
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
  [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)] [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]

variable [DecidableEq A] [∀ j, DecidableEq (B j)]

variable (G : State (System A B S))

abbrev slots {X : Type} (n : X → ℕ) := fun j => Fin (n j)

def takeSites {S : X → Type} [∀ j, Fintype (S j)] {n : X → ℕ} (hn : n ≤ width S) :
    Picks (slots n) S :=
  fun j => Classical.choice (Function.Embedding.nonempty_of_card_le
    (by simpa only [slots,Fintype.card_fin] using hn j))

omit [Fintype X] [DecidableEq X] in
lemma width_slots (n : X → ℕ) : width (slots n) = n :=
  funext fun _ => Fintype.card_fin _

def full (n : X → ℕ) :=
  if hn : n ≤ width S then (marginal G (takeSites hn)).H else 0

def bare (n : X → ℕ) :=
  if hn : n ≤ width S then (marginal G (takeSites hn)).rightMarg.H else 0

variable {G}

lemma full_eq (hs : Symmetric G) (e : Picks R S) :
    full G (width R) = (marginal G e).H := by
  rw [full,dite_eq_left (width_mono e)]
  exact (identical hs _ e (width_slots _)).1

omit [DecidableEq A] in
lemma bare_eq (hs : Symmetric G) (e : Picks R S) :
    bare G (width R) = (marginal G e).rightMarg.H := by
  rw [bare,dite_eq_left (width_mono e)]
  exact (identical hs _ e (width_slots _)).2

lemma full_end (hs : Symmetric G) : full G (width S) = G.H := by
  rw [full_eq hs (fun j => Function.Embedding.refl (S j)),marginal_refl]

lemma full_at (hs : Symmetric G) (e : Picks R S) {n : X → ℕ} (hn : n ≤ width R) :
    full (marginal G e) n = full G n := by
  rw [full,dite_eq_left hn,marginal_comp]
  exact ((full_eq hs _).symm.trans (by rw [width_slots]))

omit [DecidableEq A] in
lemma bare_at (hs : Symmetric G) (e : Picks R S) {n : X → ℕ} (hn : n ≤ width R) :
    bare (marginal G e) n = bare G n := by
  rw [bare,dite_eq_left hn,marginal_comp]
  exact ((bare_eq hs _).symm.trans (by rw [width_slots]))

end LogRank.PPT.Counts
