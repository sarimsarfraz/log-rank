module
public import LogRank.Solvable.Fold.Optimal

/-!
# Degree potential descent

For a fixed subnormal subgroup one loses at least half the weight
discarded in any optimal selection of good distinct restrictions. For
an arbitrary subgroup of a solvable group, pass first to a subnormal
refinement. The admissible selections can only shrink in this step.
-/
@[expose] public section
noncomputable section
namespace LogRank.GroupEntropy.Table
open Finset Real
open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)
  (f : G → Bool) {B ε : ℝ}

/-- Any violated test is still violated after refinement. Its loss
therefore holds for any choice of table on the subnormal subgroup. -/
theorem degree_fold_at {J H : Subgroup G} {A' : Type} [Fintype A'] (Q : Table H A')
    (hle : H ≤ J) (hH : H.IsSubnormal)
    (h : ∀ F, P.DegreeReps J (P.active (value f)) F →
      ε < ∑ a ∈ P.active (value f) \ F, P.probability f a) :
    ∃ g : G, 2 * Q.degreePotential (cut H g 1 (value f)) + ε * P.magnitude (value f) <
      2 * P.degreePotential (value f) := by
  obtain ⟨F,hF,g,hg⟩ := P.degree_fold_estimate Q (value f) hH
  have hm := h F (hF.mono hle)
  simp only [probability,← sum_div] at hm
  exact ⟨g,(add_lt_add_right ((lt_div_iff₀ (P.magnitude_pos f)).mp hm) _).trans_le hg⟩

theorem degree_fold_violation_subnormal
    (h : ¬ P.DegreeNoFoldSubnormal (P.probability f) (P.active (value f)) B ε) :
    ∃ (H : Subgroup G) (g : G), H.IsSubnormal ∧ log (H.index:ℝ) ≤ B ∧
      2 * (unitaryTable H).degreePotential (cut H g 1 (value f)) + ε * P.magnitude (value f) <
        2 * P.degreePotential (value f) := by
  unfold DegreeNoFoldSubnormal at h
  push Not at h
  obtain ⟨H,hH,hc,hm⟩ := h
  obtain ⟨g,hg⟩ := P.degree_fold_at f (unitaryTable H) le_rfl hH hm
  exact ⟨H,g,hH,hc,hg⟩

theorem degree_fold_violation [Group.IsSolvable G]
    (h : ¬ P.DegreeNoFold (P.probability f) (P.active (value f)) B ε) :
    ∃ (H : Subgroup G) (g : G), H.IsSubnormal ∧ log (H.index:ℝ) ≤ B * (1+2*B) ∧
      2 * (unitaryTable H).degreePotential (cut H g 1 (value f)) + ε * P.magnitude (value f) <
        2 * P.degreePotential (value f) :=
  P.degree_fold_violation_subnormal f fun hv => h hv.all

end LogRank.GroupEntropy.Table

