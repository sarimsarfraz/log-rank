module
public import LogRank.Interaction.Refine.Descent

/-!
# Subnormal refinement in finite solvable groups

The bound is uniform over the ambient group and the subgroup. We use
Mathlib's subnormality predicate, whose constructors give induction
along a chain of normal steps. A second induction principle below
moves to the first proper normal subgroup of the ambient group.
-/

@[expose] public section
namespace LogRank.Interaction
open Subgroup Real

variable {G : Type} [Group G] [Finite G]

/-- First proper normal descent for a subnormal subgroup. -/
theorem subnormal_first {J : Subgroup G} (hj : J.IsSubnormal) (hne : J ≠ ⊤) :
    ∃ H : Subgroup G, H.Normal ∧ J ≤ H ∧ H < ⊤ ∧
      (J.subgroupOf H).IsSubnormal ∧ (J.subgroupOf H).index < J.index := by
  obtain ⟨H,hn,hjH,hH⟩ := hj.exists_normal_and_le_and_lt_top_of_ne hne
  have hi : 1 < H.index := by
    have hu : H.index ≠ 1 := fun he => hH.ne (index_eq_one.mp he)
    have hp : 0 < H.index := index_pos
    omega
  exact ⟨H,hn,hjH,hH,hj.subgroupOf,
    (lt_mul_of_one_lt_right (Refine.rel_pos J H) hi).trans_eq (relIndex_mul_index hjH)⟩

/-- Subnormal induction from the ambient group. The motive may quantify
over every representation of the current group. -/
theorem subnormal_rec
    (P : ∀ (G : Type) [Group G] [Finite G], Subgroup G → Prop)
    (top : ∀ (G : Type) [Group G] [Finite G], P G ⊤)
    (step : ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) [H.Normal],
      H < ⊤ → ∀ K : Subgroup H, K.IsSubnormal → P H K → P G (K.map H.subtype))
    (J : Subgroup G) (hj : J.IsSubnormal) : P G J := by
  induction he : J.index using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    subst n
    by_cases h : J = ⊤
    · subst J
      exact top G
    obtain ⟨H,hn,hJ,hH,hj',hlt⟩ := subnormal_first hj h
    let _ : H.Normal := hn
    have hk := step G H hH (J.subgroupOf H) hj' (ih _ hlt _ hj' rfl)
    rw [map_subgroupOf_eq_of_le hJ] at hk
    exact hk

/-- A subgroup of log index u contains a subnormal subgroup of
log index at most 2u(1+u), with natural logarithms. -/
theorem subnormal_refinement [Group.IsSolvable G] (J : Subgroup G) :
    ∃ K : Subgroup G, K ≤ J ∧ K.IsSubnormal ∧
      log (K.index:ℝ) ≤ 2 * log (J.index:ℝ) * (1 + log (J.index:ℝ)) := by
  obtain ⟨K,hK,hs,hc⟩ := Refine.small_refinement J
  exact ⟨K,hK,hs,hc.trans (by linarith only [Refine.log_index_nn J])⟩

theorem subnormal_refinement_le [Group.IsSolvable G] (J : Subgroup G) {u : ℝ}
    (hu : log (J.index:ℝ) ≤ u) :
    ∃ K : Subgroup G, K ≤ J ∧ K.IsSubnormal ∧ log (K.index:ℝ) ≤ 2 * u * (1+u) := by
  obtain ⟨K,hK,hs,hc⟩ := subnormal_refinement J
  refine ⟨K,hK,hs,hc.trans ?_⟩
  have h := Refine.log_index_nn J
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu zero_le_two) (by linarith)
    (by linarith) (by linarith)

end LogRank.Interaction
