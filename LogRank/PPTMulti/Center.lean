module
public import LogRank.PPTMulti.Spec
public import LogRank.PPTFlags.Operations
public import LogRank.PPTBi.Operational

/-! PPT binary outcomes and fully transposed sign tests on separate sites. -/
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

variable [DecidableEq A] [∀ j, DecidableEq (B j)]

omit [Fintype A] [∀ j, Fintype (B j)] [DecidableEq X] [∀ j, DecidableEq (S j)] in
lemma pt_one (z : Mask S) :
    partialTranspose z (1 : Mat (System A B S)) = 1 := by
  ext x y
  have he : Sites.mix z x y = Sites.mix z y x ↔ x = y := by
    constructor
    · intro h
      exact (mix_twice z x y).symm.trans ((congrArg₂ (Sites.mix z) h h.symm).trans
        (mix_twice z y x))
    · rintro rfl
      rfl
  simp only [partialTranspose,of_apply,Matrix.one_apply,he]

/-- Each mask selects an arbitrary subset of the retained sites. Including A as
well corresponds to transposing the whole matrix after using the opposite mask. -/
def Measurement (M : Mat (System A B S)) : Prop :=
  ∀ z : Mask S, (partialTranspose z M).PosSemidef ∧ (partialTranspose z (1-M)).PosSemidef

omit [Fintype A] [∀ j, Fintype (B j)] [DecidableEq X] [∀ j, DecidableEq (S j)] in
lemma pt_center (M : Mat (System A B S)) (z : Mask S) :
    partialTranspose z (Bi.center M) = Bi.center (partialTranspose z M) := by
  rw [Bi.center,Bi.center]
  conv_rhs => rw [← pt_one z]
  rfl

theorem measurement_iff (M : Mat (System A B S)) :
    Measurement M ↔ FullTest (Bi.center M) := by
  have hm (z : Mask S) :
      (partialTranspose z M).PosSemidef ∧ (partialTranspose z (1-M)).PosSemidef ↔
      (partialTranspose z (Bi.center M)).IsHermitian ∧
      Contraction (partialTranspose z (Bi.center M)) := by
    rw [pt_center,Bi.signed_iff]
    conv_rhs => rw [← pt_one z]
    rfl
  constructor
  · intro h
    exact ⟨((hm _).mp (h (blank S))).1,fun z => ((hm _).mp (h z)).2⟩
  · intro h z
    exact (hm z).mpr ⟨pt_hermitian z h.1,h.2 _⟩

theorem operational (T : Mat (System A B S)) :
    FullTest T ↔ ∃ M, Measurement M ∧ Bi.center M = T := by
  constructor
  · intro h
    exact ⟨_,(measurement_iff _).mpr (by rw [Bi.center_inverse]; exact h),Bi.center_inverse T⟩
  · rintro ⟨M,h,rfl⟩
    exact (measurement_iff _).mp h

theorem probability {M N : State (System A B S)} {ε : ℝ} (h : Close M.A N.A ε)
    {E : Mat (System A B S)} (he : Measurement E) :
    |readout E M.A - readout E N.A| ≤ ε/2 := by
  have ht := h.2.2 (Bi.center E) ((measurement_iff _).mp he)
  rw [Bi.readout_center,Bi.readout_center,
    show 2 * readout E M.A - 1 - (2 * readout E N.A - 1) =
      2 * (readout E M.A - readout E N.A) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  linarith only [ht]

end LogRank.PPT.Multi
