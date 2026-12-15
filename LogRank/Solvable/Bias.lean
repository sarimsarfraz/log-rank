module
public import LogRank.Solvable.Bias.Step

/-!
# A constant coset at low Fourier weight on a solvable group

The same rank bound holds for every translated restriction and total
Fourier weight never increases. Solvability passes to all subgroups, so
a vector stabilizer can be used at every step. Costs are measured in
bits, with no rounding of intermediate indices.
-/

@[expose] public section
noncomputable section
namespace LogRank.Solvable
open GroupEntropy GroupEntropy.Table GroupBranch Bounded Finset Real
open scoped Classical

theorem low_aux {C : ℝ} (hc : 1 ≤ C) (r n : ℕ) :
    ∀ (G A : Type) [Group G] [Fintype G] [Fintype A] [Group.IsSolvable G]
      (P : Table G A) (f : G → Bool),
      (productMatrix f).rank ≤ r → P.magnitude (value f) ≤ C →
      ((¬ ∀ g, f g = f 1) → C * log (((r:ℝ) + 1) * gap f) < n) →
      ConstantCoset f (biasCost r * n) := by
  induction n with
  | zero =>
    intro G A _ _ _ _ P f hr _ hn
    apply ConstantCoset.of_constant _ (by simp)
    by_contra h
    have hh := hn h
    rw [Nat.cast_zero] at hh
    exact hh.not_ge (mul_nonneg (zero_le_one.trans hc) (log_nonneg (gap_lower hr h)))
  | succ n ih =>
    intro G A _ _ _ _ P f hr hl hn
    by_cases h : ∀ g, f g = f 1
    · exact .of_constant h (mul_nonneg (biasCost_nonneg _) (Nat.cast_nonneg _))
    obtain ⟨H,hH,g,hg⟩ := bias_step P f hr hl
    let F := GroupBranch.slice f H g
    have hr' : (productMatrix F).rank ≤ r := (slice_rank f H g).trans hr
    have hl' : (unitaryTable H).magnitude (value F) ≤ C := by
      rw [show F = GroupBranch.slice f H g from rfl, slice_value]
      exact (P.magnitude_cut _ _ _ _).trans hl
    have hn' (h' : ¬ ∀ x, F x = F 1) : C * log (((r:ℝ) + 1) * gap F) < n := by
      have he := Bounded.log_drop (GroupBranch.gap_pos hr h) (GroupBranch.gap_pos hr' h')
        (by positivity : 0 < (r:ℝ) + 1) hc hg
      have hh := hn h
      rw [Nat.cast_succ] at hh
      linarith only [he,hh]
    have hnew := ih H _ (unitaryTable H) F hr' hl' hn'
    refine (ConstantCoset.prepend H g hnew).mono ?_
    rw [Nat.cast_succ]
    linarith only [hH]

variable {G A : Type} [Group G] [Fintype G] [Fintype A] [Group.IsSolvable G]

/-- A left coset with constant sign and bounded subgroup index.
No assumption on the image sizes of supported irreducibles is needed. -/
theorem low (P : Table G A) (f : G → Bool) {r : ℕ} {C : ℝ}
    (hr : (productMatrix f).rank ≤ r) (hl : P.magnitude (value f) ≤ C) :
    ConstantCoset f (biasCost r * (C * log ((r:ℝ) + 1) + 1)) := by
  have hc := (P.magnitude_one f).trans hl
  let n := ⌊C * log ((r:ℝ) + 1)⌋₊ + 1
  have hlog : 0 ≤ C * log ((r:ℝ) + 1) :=
    mul_nonneg (zero_le_one.trans hc) (log_nonneg (by simp))
  have hn (h : ¬ ∀ g, f g = f 1) : C * log (((r:ℝ) + 1) * gap f) < n := by
    have hg := GroupBranch.gap_pos hr h
    have he := log_le_log (by positivity) (mul_le_of_le_one_right
      (show 0 ≤ (r:ℝ) + 1 by positivity) (gap_le_one f))
    unfold n
    rw [Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_left he (zero_le_one.trans hc)).trans_lt (Nat.lt_floor_add_one _)
  refine (low_aux hc r n G A P f hr hl hn).mono
    (mul_le_mul_of_nonneg_left ?_ (biasCost_nonneg _))
  unfold n
  rw [Nat.cast_succ]
  exact add_le_add (Nat.floor_le hlog) le_rfl

end LogRank.Solvable
