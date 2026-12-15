module

public import LogRank.SectionDescent.Bias
public import LogRank.Sections.Refine

/-!
# Descent when the Fourier magnitude is large
-/

@[expose] public section
noncomputable section
namespace LogRank.SectionDescent
open GroupEntropy GroupEntropy.Table GroupBranch Solvable.High Finset Real
open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A]
  {r : ℕ} {K B : ℝ}

namespace Scale

open Solvable.High

lemma refinement_cost (h : Scale r K) {n : ℕ}
    (hu : log (n:ℝ) ≤ K^501 * (1 + 32*(K^7)^2*K^501)) : bits n ≤ K^1017 := by
  have hv : 66 ≤ K := by linarith only [h.large]
  have hw := mul_le_mul_of_nonneg_right hv (pow_nonneg h.pos.le 1016)
  linarith only [bits_le n, hu, h.pow_mono (by decide : 501 ≤ 1016), hw]

/-- Translate a degree potential loss into a decrease in the count of high steps. -/
lemma fewer_rounds (P : Table G A) (f : G → Bool)
    (hr : (productMatrix f).rank ≤ r) {H : Subgroup G} {g : G} {C : ℝ} (hc : 1 ≤ C)
    (hg : 2 * (unitaryTable H).degreePotential (cut H g 1 (value f)) +
      C⁻¹ * P.magnitude (value f) < 2 * P.degreePotential (value f)) :
    Solvable.High.rounds (unitaryTable H) (GroupBranch.slice f H g) r C + 1 ≤ Solvable.High.rounds P f r C := by
  have hc' := zero_lt_one.trans_le hc
  have hl := one_le_scale r
  have hh := potential_le P f hr
  have h₁ : 1 ≤ 4 * C * scale r :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hc) hl
  have he := Bounded.log_drop (zero_lt_one.trans_le (one_le_potential P f))
    (zero_lt_one.trans_le (one_le_potential (unitaryTable H) (GroupBranch.slice f H g)))
    zero_lt_one h₁
  simp only [one_mul] at he
  apply he
  rw [slice_value]
  have hg' := mul_le_mul_of_nonneg_left hg.le hc'.le
  rw [mul_add, ← mul_assoc C C⁻¹, mul_inv_cancel₀ hc'.ne', one_mul] at hg'
  linarith only [hh, mul_le_mul_of_nonneg_left hg' (zero_le_one.trans hl)]

/-- Select a violating subgroup and refine it to a subnormal subgroup at bounded
cost. The degree potential loss persists after that refinement. -/
theorem high (h : Scale r K) (hi : Inverse) (hs : Sections.Small G (K^7))
    (P : Table G A) (f : G → Bool) (hr : (productMatrix f).rank ≤ r)
    (hl : ¬ P.magnitude (value f) ≤ K^501) :
    ∃ (H : Subgroup G) (g : G), bits H.index ≤ K^1017 ∧
      Solvable.High.rounds (unitaryTable H) (GroupBranch.slice f H g) r (K^501) + 1 ≤ Solvable.High.rounds P f r (K^501) := by
  have hn := mt (h.threshold hi hs P f hr) hl
  unfold DegreeNoFold at hn
  push Not at hn
  obtain ⟨J,hj,hm⟩ := hn
  obtain ⟨H,hle,hsub,hidx⟩ := Sections.refinement_le hs (h.one_pow 7) J hj
  obtain ⟨g,hg⟩ := P.degree_fold_at f (unitaryTable H) hle hsub hm
  exact ⟨H,g,h.refinement_cost hidx,fewer_rounds P f hr (h.one_pow 501) hg⟩

end Scale

end LogRank.SectionDescent
