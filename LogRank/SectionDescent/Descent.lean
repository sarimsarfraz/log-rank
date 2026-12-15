module

public import LogRank.SectionDescent.Potential

/-!
# A constant coset from the joint potential
-/

@[expose] public section
noncomputable section
namespace LogRank.SectionDescent
open GroupEntropy GroupEntropy.Table GroupBranch Solvable.High Finset Real
open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A]
  {r : ℕ} {K B : ℝ}

namespace Scale

/-- Iterate the joint decrease while preserving the section bound. The potential
is only required to be bounded when the current function is nonconstant. -/
theorem descent (h : Scale r K) (hi : Inverse) (n : ℕ) :
    ∀ (G A : Type) [Group G] [Fintype G] [Fintype A], Sections.Small G (K^7) →
      ∀ (P : Table G A) (f : G → Bool), (productMatrix f).rank ≤ r →
      ((¬ ∀ x, f x = f 1) → remaining P f r K < n) → ConstantCoset f (K^1017 * n) := by
  induction n with
  | zero =>
    intro G A _ _ _ hs P f hr hn
    apply ConstantCoset.of_constant _ (by simp)
    by_contra hnc
    exact (hn hnc).not_ge (by rw [Nat.cast_zero]; exact h.remaining_nn P f hr hnc)
  | succ n ih =>
    intro G A _ _ _ hs P f hr hn
    by_cases hnc : ∀ x, f x = f 1
    · exact .of_constant hnc (mul_nonneg (pow_nonneg h.pos.le 1017) (Nat.cast_nonneg _))
    obtain ⟨H,g,hH,hg⟩ := h.step P f hi hs hr hnc
    have hnew := ih H _ (hs.subgroup H) (unitaryTable H) (GroupBranch.slice f H g)
      ((slice_rank f H g).trans hr) (fun hnc' => by
        have hh := hn hnc
        rw [Nat.cast_succ] at hh
        exact lt_of_add_lt_add_right ((hg hnc').trans_lt hh))
    refine (ConstantCoset.prepend H g hnew).mono ?_
    rw [Nat.cast_succ, mul_add, mul_one, add_comm _ (K^1017)]
    exact add_le_add hH le_rfl

lemma nsteps_le (h : Scale r K) : ((⌊13 * K^503⌋₊ + 1 : ℕ) : ℝ) ≤ K^504 := by
  rw [Nat.cast_succ]
  have h₁ := h.one_pow 503
  have h₂ : 14 ≤ K := by linarith only [h.large]
  have h₃ : 0 ≤ 13 * K^503 := by linarith only [h₁]
  linarith only [Nat.floor_le h₃, h₁, mul_le_mul_of_nonneg_right h₂ (pow_nonneg h.pos.le 503)]

/-- The index of a monochromatic left coset at a fixed admissible scale. -/
theorem coset (h : Scale r K) (hi : Inverse) (hs : Sections.Small G (K^7))
    (f : G → Bool) (hr : (productMatrix f).rank ≤ r) : ConstantCoset f (K^1521) := by
  let P := unitaryTable G
  let n := ⌊13 * K^503⌋₊ + 1
  have hn (hnc : ¬ ∀ x, f x = f 1) : remaining P f r K < n := by
    unfold n
    rw [Nat.cast_succ]
    exact (h.remaining_le P f hr hnc).trans_lt (Nat.lt_floor_add_one _)
  refine (h.descent hi n G _ hs P f hr hn).mono ?_
  exact (mul_le_mul_of_nonneg_left h.nsteps_le (pow_nonneg h.pos.le 1017)).trans_eq
    (pow_add K 1017 504).symm

end Scale

end LogRank.SectionDescent
