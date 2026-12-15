module
public import LogRank.PPTBi.Center

/-! The same approximation in terms of all PPT outcome probabilities. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Bi
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Mirror Real

variable {A B C D I J K X S R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype K] [Fintype X] [Fintype S] [Fintype R]

lemma readout_bound {T : Mat X} (h : Contraction T) (G : State X) :
    |readout T G.A| ≤ 1 := by
  have he : mass G.factor = 1 := by
    rw [mass,hs,trace_mul_comm,G.factor_right,G.tr,Complex.one_re]
  unfold readout
  rw [← G.factor_right]
  exact (Complex.abs_re_le_norm _).trans (h.trace_bound G.factor he)

lemma readout_real {T : Mat X} (h : T.IsHermitian) (G : State X) :
    (readout T G.A : ℂ) = (T * G.A).trace := by
  refine Complex.conj_eq_iff_re.mp ?_
  rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,G.psd.isHermitian.eq,h.eq,
    trace_mul_comm]

variable [DecidableEq A] [DecidableEq B]

theorem probability {M N : State (A × B)} {ε : ℝ} (h : Close M.A N.A ε)
    {E : Mat (A × B)} (he : Measurement E) :
    |readout E M.A - readout E N.A| ≤ ε/2 := by
  have ht := h.2.2 (center E) ((measurement_iff _).mp he)
  rw [readout_center,readout_center,show 2 * readout E M.A - 1 - (2 * readout E N.A - 1) =
    2 * (readout E M.A - readout E N.A) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  linarith only [ht]

/-- Ordinary probabilities for both-outcome PPT measurements. The extension
is any density matrix invariant under permutations of its B sites. -/
theorem measurement {k : ℕ} (i : Fin k) (G : State (A × (Fin k → B))) (hs : Site.Symmetric G) :
    ∃ W : State (A × B),
      W.A ∈ convexHull ℝ (Set.range fun p : State A × State B => p.1.A ⊗ₖ p.2.A) ∧
      W.leftMarg = G.leftMarg ∧ W.rightMarg = (Site.one G i).rightMarg ∧
      ∀ E : Mat (A × B), Measurement E →
        |(E * (Site.one G i).A).trace.re - (E * W.A).trace.re| ≤
          11/2 * √(log (Fintype.card A:ℝ) / k) := by
  obtain ⟨W,hW,h⟩ := approximation i G hs
  refine ⟨W,hW,(State.ext h.1).trans (Site.one_left G i),State.ext h.2.1,fun E he => ?_⟩
  exact (probability (M := Site.one G i) (N := W) h he).trans_eq (by ring)

end LogRank.PPT.Bi
