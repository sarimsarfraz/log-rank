module

public import LogRank.SectionDescent.Drop

/-!
# A joint potential for the two kinds of descent
-/

@[expose] public section
noncomputable section
namespace LogRank.SectionDescent
open GroupEntropy GroupEntropy.Table GroupBranch Solvable.High Finset Real
open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A]
  {r : ℕ} {K B : ℝ}

open Bounded

/-- The rank ceiling and scale stay fixed under descent. Before the first low
step, reserve the full possible low-step budget. -/
def remaining (P : Table G A) (f : G → Bool) (r : ℕ) (K : ℝ) : ℝ :=
  if P.magnitude (value f) ≤ K^501 then K^501 * log (((r:ℝ) + 1) * gap f)
  else Solvable.High.rounds P f r (K^501) + K^501 * scale r

namespace Scale

variable (P : Table G A) (f : G → Bool)

lemma remaining_nn (h : Scale r K) (hr : (productMatrix f).rank ≤ r)
    (hn : ¬ ∀ x, f x = f 1) : 0 ≤ remaining P f r K := by
  unfold remaining
  split
  · exact mul_nonneg (pow_nonneg h.pos.le 501) (log_nonneg (gap_lower hr hn))
  · exact add_nonneg (Solvable.High.rounds_nn P f r (h.one_pow 501))
      (mul_nonneg (pow_nonneg h.pos.le 501) (scale_pos _).le)

lemma remaining_high (h : Scale r K) (hr : (productMatrix f).rank ≤ r)
    (hn : ¬ ∀ x, f x = f 1) :
    remaining P f r K ≤ Solvable.High.rounds P f r (K^501) + K^501 * scale r := by
  unfold remaining
  split
  · refine le_trans ?_ (le_add_of_nonneg_left (Solvable.High.rounds_nn P f r (h.one_pow 501)))
    have hg := GroupBranch.gap_pos hr hn
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h.pos.le 501)
    exact (log_le_log (by positivity) (mul_le_of_le_one_right
      (show 0 ≤ (r:ℝ) + 1 by positivity) (GroupBranch.gap_le_one f))).trans
      (le_add_of_nonneg_left zero_le_one)
  · exact le_rfl

lemma remaining_le (h : Scale r K) (hr : (productMatrix f).rank ≤ r)
    (hn : ¬ ∀ x, f x = f 1) : remaining P f r K ≤ 13 * K^503 := by
  have hp := h.pos
  have hi := Solvable.High.rounds_le P f (h.one_pow 501) hr
  have hj : scale r ≤ K^2 := h.le.trans (h.self_pow (by decide))
  refine (h.remaining_high P f hr hn).trans ?_
  have hh := pow_le_pow_left₀ (scale_pos r).le h.le 2
  linarith only [hi, mul_le_mul_of_nonneg_left hh (pow_nonneg hp.le 501),
    mul_le_mul_of_nonneg_left hj (pow_nonneg hp.le 501)]

/-- Each paid restriction decreases the potential by at least one or leaves a
constant function. Restriction never increases the magnitude, so a low step
cannot lead back into the high case. -/
theorem step (h : Scale r K) (hi : Inverse) (hs : Sections.Small G (K^7))
    (hr : (productMatrix f).rank ≤ r) (hn : ¬ ∀ x, f x = f 1) :
    ∃ (H : Subgroup G) (g : G), bits H.index ≤ K^1017 ∧
      ((¬ ∀ x, GroupBranch.slice f H g x = GroupBranch.slice f H g 1) →
        remaining (unitaryTable H) (GroupBranch.slice f H g) r K + 1 ≤ remaining P f r K) := by
  by_cases hl : P.magnitude (value f) ≤ K^501
  · obtain ⟨H,hH,g,hg⟩ := h.bias P f hs hr hl
    refine ⟨H,g,hH.trans (h.pow_mono (by decide)),fun hn' => ?_⟩
    have hr' := (slice_rank f H g).trans hr
    have hl' : (unitaryTable H).magnitude (value (GroupBranch.slice f H g)) ≤ K^501 := by
      rw [slice_value]
      exact (P.magnitude_cut _ _ _ _).trans hl
    rw [remaining, ite_eq_left hl', remaining, ite_eq_left hl]
    exact Bounded.log_drop (GroupBranch.gap_pos hr hn) (GroupBranch.gap_pos hr' hn')
      (by positivity) (h.one_pow 501) hg
  obtain ⟨H,g,hH,hg⟩ := h.high hi hs P f hr hl
  refine ⟨H,g,hH,fun hn' => ?_⟩
  have hle := h.remaining_high (unitaryTable H) _ ((slice_rank f H g).trans hr) hn'
  conv_rhs => rw [remaining, ite_eq_right hl]
  linarith only [hg,hle]

end Scale

end LogRank.SectionDescent
