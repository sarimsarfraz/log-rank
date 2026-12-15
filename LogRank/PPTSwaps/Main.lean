module
public import LogRank.PPTSwaps.Average
public import LogRank.PPTSwaps.Marginal
public import LogRank.PPTBi.Operational

/-! A comparison of the original score and the uniform score on doubled sites. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Swaps
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {A X I J : Type} {B R S : X → Type}

variable [Fintype X] [DecidableEq X] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
    [∀ j, Fintype (S j)] [∀ j, Nonempty (S j)]

lemma compare (e : Picks R S) (F : Picks R (Twins S) → ℝ) (hF : ∀ z, |F z| ≤ 1)
    (D : Bits R → ℝ) (c : ℝ) (h : ∀ a b, |c - F (tag a b)| ≤ D b) :
    |c - (draws (tag e (fun _ _ => false))).E F| ≤
      (equiprobable (Bits R)).E D + ∑ j, (Fintype.card (R j):ℝ)^2 / Fintype.card (S j) := by
  let U := equiprobable (Bits R)
  let f (a : Picks R S) := U.E (fun b => F (tag a b))
  have hh := abs_mean (draws e) f (fun _ => U.E D) c
    (fun a => abs_mean U (fun b => F (tag a b)) D c (h a))
  rw [Law.E_const] at hh
  refine (abs_sub_le c ((draws e).E f) _).trans (add_le_add hh ?_)
  rw [abs_sub_comm]
  exact Sample.compare e F hF

variable [Fintype A] [∀ j, Fintype (B j)] [∀ j, DecidableEq (S j)]

variable {G : State (System A (Flagged B) S)}
    {P : State (System A (Flagged B) S × System A (Flagged B) S)}

variable [DecidableEq A] [∀ j, DecidableEq (B j)]

theorem score (hs : Symmetric G) (h : Reflects G P) (e : Picks R S)
    (D : Bits R → ℝ)
    (hD : ∀ b : Bits R, ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
      (u : I × J ≃ System A (Flagged B) R), Matches b u ∧
        ∀ a : Picks R S, √(2 * conditional G
          ((u.prodCongr (Equiv.refl _)).trans (Sites.split A _ a))) ≤ D b)
    {T : Mat (System A B R)} (ht : FullTest T) :
    |readout (Sites.lift T) (marginal G e).A -
      readout (Sites.lift T) (marginal (symmetrize (Twin.double P))
        (tag e (fun _ _ => false))).A| ≤
      (equiprobable (Bits R)).E D + ∑ j, (Fintype.card (R j):ℝ)^2 / Fintype.card (S j) := by
  rw [score_draw]
  refine compare e _ (fun _ => Bi.readout_bound (Sites.lift_test ht).contraction _) D _ ?_
  intro a b
  obtain ⟨I,J,_,_,u,hu,hb⟩ := hD b
  rw [hs.eq e a]
  exact (Twin.score h a b hu ht).trans (hb a)

end LogRank.PPT.Swaps
