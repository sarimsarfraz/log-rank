module
public import LogRank.PPTAppend.Cross
public import LogRank.PPTAppend.Dephase

/-!
# A quantitative step for all future message tests
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Block
open Entropy Matrix Finset Real
open Reflection
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Table

variable {X : Type} [Fintype X] [DecidableEq X]

def potential (μ : Law X) : Potential X :=
  fun G σ => (extend G σ).H - G.H - μ.E (fun x => (σ x).H)

theorem append_statement : AppendStatement := by
  intro X _ _ μ
  refine ⟨potential μ,?_⟩
  intro K _ _ p G h
  constructor
  · intro J _ _ σ hσ
    unfold potential holevo
    constructor <;> linarith only [h.entropy_lower hσ,h.entropy_upper hσ]
  intro I _ _ ρ hρ
  refine ⟨nextLaw p ρ,extend G ρ,h.extend hρ,h.bill_add hρ,?_⟩
  intro J _ _ σ hσ T hT s hs
  have hc := (message_square h.pd hρ hσ).certificate hT hs
  have he : deviation G (extend G ρ) (extend G σ) (extend (extend G ρ) σ)
      (slot ρ K) (past ρ J K) (slot σ K) (slot σ (I × K)) T =
      fun z => loss μ (fun x y => score T (ρ x) (σ y)) (paired G z) := by
    funext z
    rw [deviation,h.eval_initial hρ hσ,reference_score,reference_score,Good.loss_paired]
  have hd : -gap G (extend G ρ) (extend G σ) (extend (extend G ρ) σ) =
      potential μ (extend G ρ) σ - potential μ G σ := by
    unfold gap potential
    ring
  rwa [he,hd] at hc

end LogRank.PPT.Block

