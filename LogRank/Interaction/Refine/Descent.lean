module
public import LogRank.Interaction.Refine.Core
public import Mathlib.GroupTheory.IsSubnormal

/-!
# Refining a subgroup to a subnormal subgroup

For any proper J choose a maximal M containing it, pass to the
normal core of M, and repeat with the intersection with J. The
remaining index drops by at least the factor [G : M]. We retain
the stronger natural-log bound u + 2u² through the recursion.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Refine
open Subgroup Real
open scoped Classical

variable {G : Type} [Group G] [Finite G] {J M : Subgroup G}

theorem remaining_index (h : J ≤ M) :
    (J.subgroupOf M.normalCore).index * M.index ≤ J.index := by
  have hh := relIndex_le_of_le_right M.normalCore_le (rel_pos J M).ne'
  exact (Nat.mul_le_mul_right M.index hh).trans_eq (relIndex_mul_index h)

theorem remaining_lt (h : J ≤ M) (hm : IsCoatom M) :
    (J.subgroupOf M.normalCore).index < J.index := by
  have hm' : M.index ≠ 1 := fun e => hm.1 (index_eq_one.mp e)
  have hm'' : 0 < M.index := index_pos
  have hi : 0 < (J.subgroupOf M.normalCore).index := index_pos
  exact (lt_mul_of_one_lt_right hi (by omega : 1 < M.index)).trans_le (remaining_index h)

theorem log_index_add (h : J ≤ M) :
    log ((J.subgroupOf M.normalCore).index:ℝ) + log (M.index:ℝ) ≤ log (J.index:ℝ) := by
  have hi : 0 < ((J.subgroupOf M.normalCore).index:ℝ) := Nat.cast_pos.mpr index_pos
  have hm : 0 < (M.index:ℝ) := Nat.cast_pos.mpr index_pos
  rw [← log_mul hi.ne' hm.ne']
  exact log_le_log (mul_pos hi hm) (by exact_mod_cast remaining_index h)

theorem cost_add {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a+b ≤ u) :
    a*(1+2*a) + b*(1+2*b) ≤ u*(1+2*u) := by
  refine le_trans (b := (a+b)*(1+2*(a+b))) ?_ ?_
  · nlinarith
  exact mul_le_mul hu (by linarith) (by linarith) (by linarith)

theorem small_refinement [Group.IsSolvable G] (J : Subgroup G) :
    ∃ K : Subgroup G, K ≤ J ∧ K.IsSubnormal ∧
      log (K.index:ℝ) ≤ log (J.index:ℝ) * (1+2*log (J.index:ℝ)) := by
  induction he : J.index using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    subst n
    by_cases hj : J = ⊤
    · subst J
      exact ⟨⊤,le_rfl,IsSubnormal.top,by simp⟩
    obtain ⟨M,hjm,hm⟩ := exists_maximal_over J hj
    obtain ⟨K,hK,hs,hc⟩ := ih _ (remaining_lt hjm hm) (J.subgroupOf M.normalCore) rfl
    refine ⟨K.map M.normalCore.subtype,?_,hs.trans' M.normalCore_normal.isSubnormal,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact hK hx
    have hk : 0 < (K.index:ℝ) := Nat.cast_pos.mpr index_pos
    have hn : 0 < (M.normalCore.index:ℝ) := Nat.cast_pos.mpr index_pos
    rw [index_map_subtype,Nat.cast_mul,log_mul hk.ne' hn.ne']
    exact (add_le_add hc (maximal_core_bound hm)).trans
      (cost_add (log_index_nn _) (log_index_nn _) (log_index_add hjm))

end LogRank.Interaction.Refine
