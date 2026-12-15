module
public import LogRank.PPTCounts.Complement

/-! Entropy on the three tensor factors selected by nested site embeddings. -/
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

def cut (A : Type) (B : X → Type) (e : Picks R S) (f : Picks U R) :
    (System A B U × Coords B (Sites.Rest f)) × Coords B (Sites.Rest e) ≃ System A B S :=
  ((Sites.split A B f).prodCongr (Equiv.refl _)).trans (Sites.split A B e)

variable {G : State (System A B S)} (e : Picks R S) (f : Picks U R)

omit [DecidableEq A] in
lemma oldSites (h : Symmetric G) :
    (G.pull (Mirror.first (cut A B e f))).rightMarg.H =
      bare G (width S - width U) := by
  rw [← bare_rest h (thenPick f e)]
  apply entropy_eq G ((Equiv.prodComm _ _).trans (Mirror.first (cut A B e f)))
    ((Equiv.prodComm _ _).trans (Sites.split A B (thenPick f e)))
  · intro x y
    exact (Prod.mk.injEq ..).to_iff.trans (omitted e f x.2 y.2)
  · intro x y
    exact Iff.rfl

lemma newSites (h : Symmetric G) :
    (G.pull (Mirror.second (cut A B e f))).rightMarg.H =
      full G (width S - width (Sites.Rest f)) := by
  let g := thenPick (outside f) e
  rw [← rest_card g,full_eq h (outside g)]
  apply entropy_eq G ((Equiv.prodComm _ _).trans (Mirror.second (cut A B e f)))
    (Sites.split A B (outside g))
  · intro x y
    change ((x.1,part f (part e x.2)),part (outside e) x.2) =
      ((y.1,part f (part e y.2)),part (outside e) y.2) ↔
        (x.1,part (outside g) x.2) = (y.1,part (outside g) y.2)
    unfold g
    simp only [Prod.mk.injEq,and_assoc,← omitted,outside_outside]
  · intro x y
    exact (outside_outside g x.2 y.2).symm

omit [DecidableEq A] in
lemma unused (h : Symmetric G) :
    (G.pull (cut A B e f)).rightMarg.H = bare G (width S - width R) := by
  rw [← bare_rest h e]
  apply entropy_eq G ((Equiv.prodComm _ _).trans (cut A B e f))
    ((Equiv.prodComm _ _).trans (Sites.split A B e))
  · exact fun _ _ => Iff.rfl
  · exact fun _ _ => (Sites.split A B f).symm.injective.eq_iff

lemma difference (h : Symmetric G) :
    Mirror.conditional G (cut A B e f) =
      value G (width U) (width S) - value G (width U) (width S - width (Sites.Rest f)) := by
  have he : width S - width (Sites.Rest f) - width U = width S - width R := by
    rw [rest_card f]
    funext j
    simp only [Pi.sub_apply,Nat.sub_sub,Nat.sub_add_cancel (width_mono f j)]
  rw [Mirror.conditional,value,value,full_end h,he]
  have hl := oldSites e f h
  have hr := newSites e f h
  have hk := unused e f h
  rw [← hl,← hr,← hk]
  rw [show ∀ a b c d : ℝ, a+b-c-d = a-c-(d-b) by intros; ring]
  congr!

lemma difference_at (h : Symmetric G) (g : Picks V S) (a : Picks R V) :
    Mirror.conditional (marginal G g) (cut A B a f) =
      value G (width U) (width V) - value G (width U) (width V - width (Sites.Rest f)) := by
  rw [difference a f (h.marginal g),value_at h g _ le_rfl,
    value_at h g _ (show width V - width (Sites.Rest f) ≤ width V from fun _ => Nat.sub_le _ _)]

end LogRank.PPT.Counts
