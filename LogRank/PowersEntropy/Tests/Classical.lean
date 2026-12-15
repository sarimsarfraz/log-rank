module
public import LogRank.PowersEntropy.Tests.Repeat
public import LogRank.PowersEntropy.ComparisonSpec

/-! The classical comparison of strings with identical one-letter marginals. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {I J ι X : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype ι] [DecidableEq ι] [Fintype X]

lemma string_lower {P Q : Law (I → J)} {p : Law J} {q : J → ℝ} {ε : ℝ}
    (hac : P.AC Q) (hm : ∀ i : I, P.push (fun z => z i) = p)
    (hw : ∀ j, 0 < q j + ε)
    (hq : ∀ z : I → J, Q z ≤ 2 * ∏ i, (q (z i) + ε)) :
    (Fintype.card I:ℝ) * testKL p q ε ≤ P.KL Q + log 2 := by
  have hp (z : I → J) (hz : 0 < P z) (i : I) : 0 < p (z i) := by
    rw [← hm i]
    exact (P.push_pos_iff _ _).mpr ⟨z,hz,rfl⟩
  have ha : P.AC (p.samples I) := by
    intro z hz
    rw [Law.samples_apply]
    exact prod_pos fun i _ => hp z hz i
  let L (j : J) := log (p j / (q j + ε))
  have he : P.E (fun z => ∑ i, L (z i)) = (Fintype.card I:ℝ) * testKL p q ε := by
    rw [Law.E_sum]
    have hx (i : I) : P.E (fun z => L (z i)) = testKL p q ε := by
      rw [← Law.E_push P (fun z => z i) L,hm i]
      rfl
    simp only [hx,sum_const,card_univ,nsmul_eq_mul]
  have hc : P.E (fun z => ∑ i, L (z i)) + P.KL (p.samples I) ≤ P.KL Q + log 2 := by
    rw [Law.KL,Law.KL,← Law.E_add]
    nth_rw 1 [← P.E_const (log 2)]
    rw [← Law.E_add]
    apply P.E_mono
    intro z hz
    have hl := log_le_log (hac z hz) (hq z)
    rw [log_mul (by norm_num) (prod_pos (fun i _ => hw (z i))).ne',
      log_prod (fun i _ => (hw (z i)).ne')] at hl
    have hf : ∑ i, L (z i) = (∑ i, log (p (z i))) - ∑ i, log (q (z i) + ε) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => log_div (hp z hz i).ne' (hw (z i)).ne'
    rw [hf,Law.samples_apply,log_prod (fun i _ => (hp z hz i).ne')]
    linarith only [hl]
  rw [he] at hc
  exact (le_add_of_nonneg_right (Law.KL_nonneg ha)).trans hc

namespace Measurement

def deviation (M : Measurement J ι) (e : Ensemble X ι) (q : J → ℝ) (ε : ℝ) (x : X) : Prop :=
  ∃ j, q j + ε < e.test (M.F j) x

lemma string_upper (M : Measurement J ι) (e : Ensemble X ι) {q : J → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hq : ∀ j, 0 ≤ q j)
    (hbad : e.μ.prob (M.deviation e q ε) ≤ ε ^ Fintype.card I)
    (z : I → J) :
    (M.repeated I).law (e.copies I).state z ≤ 2 * ∏ i, (q (z i) + ε) := by
  let T := ∏ i, (q (z i) + ε)
  have ht : ε ^ Fintype.card I ≤ T := by
    have he : ε ^ Fintype.card I = ∏ _ : I, ε := by simp
    rw [he]
    exact Finset.prod_le_prod₀ (fun _ _ => hε.le) fun _ _ => le_add_of_nonneg_left (hq _)
  have ht0 : 0 ≤ T := (pow_nonneg hε.le _).trans ht
  change (M.repeated I).mass (e.copies I).state z ≤ 2 * T
  rw [M.repeated_mass,two_mul]
  refine le_trans ?_ (add_le_add_left (hbad.trans ht) T)
  rw [Law.prob_E,← e.μ.E_const T,← e.μ.E_add]
  apply e.μ.E_mono
  intro x hx
  have hn (i : I) (_ : i ∈ univ) : 0 ≤ e.test (M.F (z i)) x :=
    quad_nonneg (M.contractive _).1 _
  split
  next =>
    refine le_trans ?_ (le_add_of_nonneg_right ht0)
    have h := Finset.prod_le_prod₀ hn (fun i _ => ((M.contractive (z i)).le _).trans_eq (e.unit x hx))
    simpa only [prod_const_one] using h
  next h =>
    rw [zero_add]
    exact Finset.prod_le_prod₀ hn fun i _ => le_of_not_gt fun hi => h ⟨z i,hi⟩

theorem compare (M : Measurement J ι) {Y : Type} [Fintype Y]
    (a : Ensemble X ι) (b : Ensemble Y ι) {q : J → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hq : ∀ j, 0 ≤ q j)
    (hbad : b.μ.prob (M.deviation b q ε) ≤ ε ^ Fintype.card I)
    (ha : (a.copies I).state.AC (b.copies I).state) :
    (Fintype.card I:ℝ) * testKL (M.mass a.state) q ε ≤
      (a.copies I).state.rel (b.copies I).state + log 2 := by
  refine (string_lower ((M.repeated I).law_ac ha) (M.repeated_coord a)
    (fun j => add_pos_of_nonneg_of_pos (hq j) hε) (M.string_upper b hε hq hbad)).trans ?_
  exact add_le_add ((M.repeated I).dpi ha) le_rfl

end Measurement
end LogRank.PowersEntropy
