module
public import LogRank.PPTBi.Criterion

/-! Binary effects and centered PPT tests correspond exactly. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Bi
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Mirror Real

variable {A B C D I J K X S R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype K] [Fintype X] [Fintype S] [Fintype R]

variable [DecidableEq A] [DecidableEq B] [DecidableEq X]

omit [Fintype A] [Fintype B] in
lemma pt_center (M : Mat (A × B)) : pt (center M) = center (pt M) := by
  have he (N : Mat (A × B)) : center N = N - (1-N) := by unfold center; abel
  rw [he,he,show pt (M - (1-M)) = pt M - pt (1-M) from rfl,pt_complement]

lemma signed_iff (M : Mat X) :
    (center M).IsHermitian ∧ Contraction (center M) ↔ M.PosSemidef ∧ (1-M).PosSemidef := by
  constructor
  · rintro ⟨hm,hc⟩
    refine ⟨effect_uncenter hm hc,effect_uncenter ?_ ?_⟩
    · rw [show center (1-M) = -center M by unfold center; abel]
      exact hm.neg
    · rw [show center (1-M) = -center M by unfold center; abel]
      exact hc.neg
  · rintro ⟨hm,hc⟩
    exact ⟨(hm.isHermitian.add hm.isHermitian).sub isHermitian_one,effect_center hm hc⟩

theorem measurement_iff (M : Mat (A × B)) : Measurement M ↔ Test (center M) := by
  rw [Measurement,Test,pt_complement,pt_center]
  constructor
  · rintro ⟨hm,hc,hp,hq⟩
    obtain ⟨hh,ht⟩ := (signed_iff _).mpr ⟨hm,hc⟩
    exact ⟨hh,ht,effect_center hp hq⟩
  · rintro ⟨hm,hc,hp⟩
    obtain ⟨hh,ht⟩ := (signed_iff _).mp ⟨hm,hc⟩
    refine ⟨hh,ht,(signed_iff _).mp ⟨?_,hp⟩⟩
    rw [← pt_center]
    exact herm_pt hm

omit [Fintype X] in
lemma center_inverse (T : Mat X) : center ((1/2:ℝ) • (T+1)) = T := by
  rw [center,← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul,add_sub_cancel_right]

theorem operational (T : Mat (A × B)) :
    Test T ↔ ∃ M, Measurement M ∧ center M = T := by
  constructor
  · intro h
    exact ⟨_,(measurement_iff _).mpr (by rw [center_inverse]; exact h),center_inverse T⟩
  · rintro ⟨M,h,rfl⟩
    exact (measurement_iff _).mp h

lemma readout_center (M : Mat X) (G : State X) :
    readout (center M) G.A = 2*readout M G.A - 1 := by
  simp only [readout,center,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,trace_add,trace_sub,
    Complex.sub_re,Complex.add_re,G.tr,Complex.one_re,two_mul]

end LogRank.PPT.Bi
