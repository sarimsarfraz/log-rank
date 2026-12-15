module
public import LogRank.PPTCounts.Change

/-! Choosing the new lengths before all tests and all samples of sites. -/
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

def Controls (H : State (System A (Flagged B) S)) (D : Bits R → ℝ) : Prop :=
  ∀ b : Bits R, ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
    (u : I × J ≃ System A (Flagged B) R), Matches b u ∧
      ∀ a : Picks R S, √(2 * Mirror.conditional H
        ((u.prodCongr (Equiv.refl _)).trans (Sites.split A _ a))) ≤ D b

lemma control {H : State (System A (Flagged B) S)} (h : Symmetric H) (g : Picks V S) :
    Controls (marginal H g) (fun b : Bits R => √(2 * changeIn H (width V) b)) := by
  intro b
  refine ⟨_,_,inferInstance,inferInstance,Sites.split A (Flagged B) (stay b),stay_matches _ _ b,fun a => ?_⟩
  refine le_of_eq (congrArg (fun t => √(2 * t)) ?_)
  refine Eq.trans ?_ (exact_cost h g a b)
  unfold cut
  congr!

variable [Nonempty A] [∀ j, Nonempty (B j)] {H : State (System A (Flagged B) S)}

theorem select_lengths (h : Symmetric H)
    (hk : ∀ j, 0 < width S j) (hm : ∀ j, width R j ≤ (3*width S j+3)/4)
    (hd : 0 ≤ Multi.budget A B R) :
    ∃ (n : X → ℕ) (g : Picks (slots n) S) (_ : Picks R (slots n)) (D : Bits R → ℝ),
      (∀ j, 3 * width S j ≤ 4 * n j) ∧ Controls (marginal H g) D ∧
      (equiprobable (Bits R)).E D ≤ 4 * √(Multi.budget A B R * Multi.fraction R S) := by
  let F (l : ∀ j, Length (width S j)) (b : Bits R) :=
    changeIn H (fun j => (l j).val) b
  have hl (l : ∀ j, Length (width S j)) : width R ≤ (fun j => (l j).val) :=
    fun j => (hm j).trans (Length.lower _)
  have hu (l : ∀ j, Length (width S j)) : (fun j => (l j).val) ≤ width S :=
    fun j => Length.upper _
  obtain ⟨l,hL⟩ := Sample.select (width S) F
    (fun l b => change_nonneg h (hl l) (hu l) b) (average h hk hm hd)
  let n : X → ℕ := fun j => (l j).val
  obtain ⟨a⟩ := exists_picks ((hl l).trans_eq (width_slots n).symm)
  refine ⟨n,takeSites (hu l),a,_,fun j => Length.scale (l j),control h _,?_⟩
  rw [width_slots]
  exact hL

end LogRank.PPT.Counts
