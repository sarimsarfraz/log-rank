module

public import LogRank.ScaleGaussian.Main

/-!
# The moment exponent for a prescribed transfer constant
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleGaussian
open MeasureTheory Finset
open scoped Classical NNReal ComplexConjugate

open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers ScalePass

/-- The exponent specified for the common moment theorem, with base equal
to one ten-thousandth. -/
def exponent (c : ℝ) := (10:ℝ)^(-12:ℤ) * c * base

lemma estimates_at_rate {c A : ℝ} {L : ℕ} (hc : 0 < c) (hu : c < 1/1000)
    (ha : 1 ≤ A) (hp : Transfer c A L) (hl : LinearTransfer A L) :
    ∃ E M, Estimates (exponent c) E M := by
  have hα : 0 < exponent c := by unfold exponent base; positivity
  have hs : gaugeRate (exponent c) ≤ base/100 := by
    unfold gaugeRate exponent base
    norm_num
    linarith only [hu]
  have hg : 11*gaugeRate (exponent c) ≤ c*base := by
    unfold gaugeRate exponent base
    norm_num
    linarith only [hc]
  obtain ⟨B,N,hB,hN,hb⟩ := pencils hl (zero_le_one.trans ha)
  let E := max B (ScalePrice.sufficient A)
  obtain ⟨M,hm⟩ := ScalePrice.extraction hp (zero_le_one.trans ha)
    (show ScalePrice.sufficient A ≤ E from le_max_right _ _) hα hs hg
  have hE : B ≤ E := le_max_left _ _
  exact ⟨E,max N M,hα,hs,hB.trans hE,hN.trans (le_max_left _ _),
    hm _ (le_max_right _ _),hb hE (le_max_left _ _)⟩

/-- Retain the prescribed exponent through the pass schedule. -/
lemma model_at_rate {α E : ℝ} {M : ℕ} (he : Estimates α E M) :
    ∃ C, 1 ≤ C ∧ GaussianModel α C := by
  obtain ⟨J,hJ⟩ := regularization
  obtain ⟨i,hi,hpoly⟩ := polynomial α E
  have hC : 1 ≤ price (2*i) (M+J+10) :=
    (show (1:ℝ) ≤ (M+J+10:ℕ) by exact_mod_cast (show 1 ≤ M+J+10 by omega)).trans
      (price_le (by omega))
  refine ⟨_,hC,of_common (ScaleCommon.MixedSchedule.common ?_)⟩
  intro n d K H δ hn hk hh hδ hδ' hcost
  obtain ⟨hb,hs,hg,hα,hc⟩ := hpoly ((n+d)^2)
  let A := (2+(((n+d)^2:ℕ):ℝ))^i
  have ha : 1 ≤ A := (by norm_num : (1:ℝ) ≤ 10000).trans hb
  let s : Stage :=
    ⟨K,A^3,α,E,1/A^100,M,J,hk,one_le_pow₀ ha,
      one_div_pos.mpr (pow_pos (zero_lt_one.trans_le ha) _),
      one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ ha) |>.trans (by norm_num),he,hJ⟩
  have sh : Shape s (ScaleCommon.weightLimit n d) A := ⟨hb,hs,hg,hα,hc,rfl,rfl⟩
  obtain ⟨hu,hW,hδi⟩ := ScaleCommon.input_logs hh hδ hδ'
  obtain ⟨k,hk',hsteps⟩ := iterations hn
  have ht := ScaleCommon.allowance hu hi (M+J+10) d hsteps
  have hm := ScaleCommon.high n d
  exact sh.program k hk' hn hm hu (by linarith only [hh]) hδ hW hδi
    (ht.trans hcost) (cost_le s hm)

theorem from_transfer {c A : ℝ} {L : ℕ} (hc : 0 < c) (hu : c < 1/1000)
    (ha : 1 ≤ A) (hp : Transfer c A L) (hl : LinearTransfer A L) :
    ∃ C, 1 ≤ C ∧ GaussianModel (exponent c) C := by
  obtain ⟨_,_,he⟩ := estimates_at_rate hc hu ha hp hl
  exact model_at_rate he

/-- Transfer and the Gaussian moment theorem use exactly the same constant c. -/
theorem transfer_and_model : ∃ c : ℝ, 0 < c ∧ c < 1/1000 ∧
    ∃ A : ℝ, 1 ≤ A ∧ ∃ L : ℕ, Transfer c A L ∧ LinearTransfer A L ∧
      ∃ C : ℝ, 1 ≤ C ∧ GaussianModel (exponent c) C := by
  obtain ⟨c,hc,hu,A,ha,L,hp,hl⟩ := transfer
  exact ⟨c,hc,hu,A,ha,L,hp,hl,from_transfer hc hu ha hp hl⟩

#print axioms from_transfer
#print axioms transfer_and_model

end LogRank.ScaleGaussian
