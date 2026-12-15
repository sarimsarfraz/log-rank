module
public import LogRank.PPTMulti.Step

/-! Iteration at a common error for arbitrarily long extension profiles. -/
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

variable {G : State (System A (Flagged B) S)} [∀ j, Nonempty (R j)]

/-- At each iteration every group gains at least one site. The weighted
sampling fraction contracts by a factor of at least three halves. -/
theorem extend (hs : Symmetric G) (e : Picks R S) (n : ℕ) :
    ∃ (U : X → Type) (_ : ∀ j, Fintype (U j)) (_ : ∀ j, DecidableEq (U j))
      (Q : State (System A (Flagged B) U)) (f : Picks R U),
      (∀ j, Fintype.card (S j) + n ≤ Fintype.card (U j)) ∧ Symmetric Q ∧
      Close (output G e) (output Q f) (32 * √(budget A B R * fraction R S)) := by
  induction n generalizing S with
  | zero => exact ⟨S,inferInstance,inferInstance,G,e,fun _ => le_rfl,hs,
      (Close.refl _).mono (by positivity)⟩
  | succ n ih =>
    obtain ⟨U,hu,du,H,f,hg,hh,hc⟩ := step hs e
    obtain ⟨V,hv,dv,Q,p,hl,ht,hq⟩ := ih hh f
    have := nonempty_of_picks e
    have := nonempty_of_picks f
    obtain ⟨ha,hb⟩ := spaces G e
    have hd := budget_nn A B R
    refine ⟨V,hv,dv,Q,p,fun j => ?_,ht,
      (hc.trans hq).mono (charge (mul_nonneg hd (fraction_nn R U)) ?_)⟩
    · have := hg j
      have := hl j
      have := Fintype.card_pos (α := S j)
      omega
    linarith only [mul_le_mul_of_nonneg_left (fraction_step R hg) hd]

end LogRank.PPT.Multi
