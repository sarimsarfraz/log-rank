module
public import LogRank.PPTVerifier.Basic
public import LogRank.PPTBi.Operational
public import LogRank.PPTFlags.Operations

/-! The two partial-transpose inequalities imply a centered fully PPT test. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Verifier
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {X : Type} {B : X → Type} {t : ℕ}

variable [Fintype X] [DecidableEq X] [∀ j, Fintype (B j)]

variable [∀ j, DecidableEq (B j)]

variable {M : Mat (Proofs B)}

omit [∀ j, Fintype (B j)] [DecidableEq X] in
lemma pt_one (z : Mask (Single X)) :
    partialTranspose z (1 : Mat (Proofs B)) = 1 := by
  ext x y
  have he : Sites.mix z x y = Sites.mix z y x ↔ x = y := by
    constructor
    · intro h
      exact (mix_twice z x y).symm.trans ((congrArg₂ (Sites.mix z) h h.symm).trans
        (mix_twice z y x))
    · rintro rfl
      rfl
  simp only [partialTranspose,of_apply,Matrix.one_apply,he]

lemma Measurement.center (h : Measurement M) : FullTest (Bi.center M) := by
  have hp (z : Mask (Single X)) := (h z).1
  have hc (z : Mask (Single X)) : (1 - partialTranspose z M).PosSemidef := by
    rw [← pt_one z]
    exact (h z).2
  refine ⟨((Bi.signed_iff _).mpr ⟨hp (blank _),hc (blank _)⟩).1,fun z => ?_⟩
  have he : partialTranspose z (Bi.center M) = Bi.center (partialTranspose z M) := by
    rw [Bi.center,Bi.center]
    conv_rhs => rw [← pt_one z]
    rfl
  rw [he]
  exact Bi.effect_center (hp z) (hc z)

lemma Measurement.probability (h : Measurement M) (G : State (Proofs B)) :
    readout M G.A ∈ Set.Icc (0:ℝ) 1 := by
  have hh := Bi.readout_bound h.center.contraction G
  rw [Bi.readout_center,abs_le] at hh
  exact ⟨by linarith,by linarith⟩

lemma Measurement.accept (h : Measurement M) (G : State (Slots B t)) :
    Verifier.accept M G ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Law.E_nonneg _ (fun z => (h.probability (select G z)).1),
    Law.E_le_of_forall_le _ (fun z _ => (h.probability (select G z)).2)⟩

end LogRank.PPT.Verifier
