module
public import LogRank.PPTVerifier.Uniform
public import LogRank.PPTVerifier.Effect
public import LogRank.PPTVerifier.Rounding

/-! One product mixture controls the acceptance of every fully PPT verifier. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Verifier
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {X : Type} {B : X → Type} {t : ℕ}

variable [Fintype X] [DecidableEq X] [∀ j, Fintype (B j)]

variable {M : Mat (Proofs B)}

lemma bound_mixture {s : ℝ} (hs : ∀ β, readout M (product β).A ≤ s)
    {W : Mat (Proofs B)} (hW : W ∈ convexHull ℝ (powers Unit B (Single X))) :
    readout M W ≤ s := by
  refine convexHull_min (t := {N | readout M N ≤ s}) ?_ ?_ hW
  · rintro _ ⟨⟨α,β⟩,rfl⟩
    rw [show α = emptyRegister from unique α]
    exact hs β
  · intro P hp Q hq a b ha hb hab
    change readout M P ≤ s at hp
    change readout M Q ≤ s at hq
    change readout M (a • P + b • Q) ≤ s
    have he : readout M (a • P + b • Q) = a*readout M P + b*readout M Q := by
      simp only [readout,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,Complex.add_re,
        Complex.real_smul,Complex.re_ofReal_mul]
    rw [he]
    refine (add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)).trans_eq ?_
    rw [← add_mul,hab,one_mul]

theorem common (h : Multi.Approximation 32) {Δ : ℝ} (hΔ : 0 < Δ)
    (ht : required B Δ ≤ (2:ℝ)^t) (G : State (Slots B t)) :
    ∃ W : State (Proofs B), W.A ∈ convexHull ℝ (powers Unit B (Single X)) ∧
      ∀ [∀ j, DecidableEq (B j)] (M : Mat (Proofs B)), Measurement M →
        |accept M G - readout M W.A| ≤ Δ/2 := by
  let e := pick X t (fun _ _ => false)
  obtain ⟨W,hW,hw⟩ := h (symmetrize G) (symmetric G) e
  refine ⟨W,hW,?_⟩
  intro _ M hm
  have hh := (hw.2.2 (Bi.center M) hm.center).trans (error B hΔ ht)
  rw [Bi.readout_center,Bi.readout_center,← accept_eq,
    show 2 * accept M G - 1 - (2 * readout M W.A - 1) =
      2 * (accept M G - readout M W.A) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  linarith only [hh]

variable [∀ j, DecidableEq (B j)]

theorem soundness (h : Multi.Approximation 32) {Δ s : ℝ} (hΔ : 0 < Δ)
    (ht : required B Δ ≤ (2:ℝ)^t) (hm : Measurement M)
    (hs : ∀ β, readout M (product β).A ≤ s) (G : State (Slots B t)) :
    accept M G ≤ s + Δ/2 := by
  obtain ⟨W,hW,hw⟩ := common h hΔ ht G
  linarith only [(abs_le.mp (hw M hm)).2,bound_mixture hs hW]

end LogRank.PPT.Verifier
