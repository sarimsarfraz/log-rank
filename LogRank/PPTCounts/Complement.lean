module
public import LogRank.PPTCounts.Profiles

/-! Tracing out the spectator and an arbitrary selection of sites. -/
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

variable (G : State (System A B S))

lemma other (e : Picks R S) :
    (G.pull (Sites.split A B e)).rightMarg = (marginal G (outside e)).rightMarg := by
  change G.retain ((Equiv.prodComm _ _).trans (Sites.split A B e)) =
    (G.retain (Sites.split A B (outside e))).retain (Equiv.prodComm _ _)
  rw [State.retain_retain]
  apply G.retain_congr
  · exact fun _ => rfl
  intro x y
  change (x.1,part e x.2) = (y.1,part e y.2) ↔
    (x.1,part (outside (outside e)) x.2) = (y.1,part (outside (outside e)) y.2)
  rw [Prod.mk.injEq,Prod.mk.injEq,outside_outside]

variable {G} [DecidableEq A] [∀ j, DecidableEq (B j)]

omit [DecidableEq A] in
lemma bare_rest (hs : Symmetric G) (e : Picks R S) :
    (G.pull (Sites.split A B e)).rightMarg.H = bare G (width S - width R) := by
  rw [other,← rest_card e,bare_eq hs (outside e)]

/-- Difference between entropy on n sites and entropy after dropping
the spectator and c of the sites, with componentwise counts. -/
def value (G : State (System A B S)) (c n : X → ℕ) : ℝ :=
  bare G (n-c) - full G n

lemma value_eq (hs : Symmetric G) (e : Picks R S) :
    value G (width R) (width S) = Mirror.potential (G.pull (Sites.split A B e)) := by
  rw [value,Mirror.potential,bare_rest hs,full_end hs,State.pull_entropy]

lemma value_at (hs : Symmetric G) (e : Picks R S) (c : X → ℕ) {n : X → ℕ} (hn : n ≤ width R) :
    value (marginal G e) c n = value G c n := by
  rw [value,value,bare_at hs _ (show n-c ≤ width R from
    fun j => (Nat.sub_le _ _).trans (hn j)),full_at hs _ hn]

end LogRank.PPT.Counts
