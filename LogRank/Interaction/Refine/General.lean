module
public import LogRank.Interaction.Refine.Descent

/-!
# Subnormal refinement from a primitive quotient estimate

This is the reduction for the general finite group case. The hypothesis
is a bound for the order of the faithful action of a subnormal subgroup
on the cosets of a maximal subgroup. No such estimate for arbitrary
finite groups is taken as an axiom. In the solvable case the estimate
is proved in `Refine.Core`.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Refine
open Subgroup Real

variable {G : Type} [Group G] [Finite G]

/-- Log order bound for primitive quotients of subnormal subgroups. -/
def CoreBound (G : Type) [Group G] (F : ℝ → ℝ) : Prop :=
  ∀ H : Subgroup G, H.IsSubnormal → ∀ M : Subgroup H, IsCoatom M →
    log (M.normalCore.index:ℝ) ≤ F (log (M.index:ℝ))

theorem solvable_core_bound [Group.IsSolvable G] :
    CoreBound G (fun u => u * (1 + 2 * u)) := by
  intro H _ M hm
  exact maximal_core_bound hm

/-- Track the remaining index inside a subnormal ambient subgroup. -/
theorem refine_inside {F : ℝ → ℝ} (hF : CoreBound G F) (h₀ : 0 ≤ F 0)
    (hadd : ∀ {a b u : ℝ}, 0 ≤ a → 0 ≤ b → a+b ≤ u → F a + F b ≤ F u)
    (J H : Subgroup G) (hs : H.IsSubnormal) :
    ∃ K : Subgroup G, K ≤ H ⊓ J ∧ K.IsSubnormal ∧
      log (K.index:ℝ) ≤ log (H.index:ℝ) + F (log (J.relIndex H:ℝ)) := by
  induction he : J.relIndex H using Nat.strong_induction_on generalizing H with
  | ind n ih =>
    subst n
    by_cases hle : H ≤ J
    · refine ⟨H,le_inf le_rfl hle,hs,?_⟩
      rw [relIndex_eq_one.mpr hle,Nat.cast_one,log_one]
      exact le_add_of_nonneg_right h₀
    obtain ⟨M,hjm,hm⟩ := exists_maximal_over (J.subgroupOf H)
      (fun h => hle (subgroupOf_eq_top.mp h))
    let U := M.normalCore.map H.subtype
    have hun : U.IsSubnormal := M.normalCore_normal.isSubnormal.trans' hs
    have he : J.relIndex U = ((J.subgroupOf H).subgroupOf M.normalCore).index :=
      (relIndex_comap J H.subtype M.normalCore).symm
    have ht : J.relIndex U < J.relIndex H := he.trans_lt (remaining_lt hjm hm)
    obtain ⟨K,hK,hks,hkc⟩ := ih _ ht U hun rfl
    refine ⟨K,hK.trans (inf_le_inf (map_subtype_le _) le_rfl),hks,hkc.trans ?_⟩
    have hi : 0 < (H.index:ℝ) := Nat.cast_pos.mpr index_pos
    have hm' : 0 < (M.normalCore.index:ℝ) := Nat.cast_pos.mpr index_pos
    rw [he,index_map_subtype,Nat.cast_mul,log_mul hm'.ne' hi.ne']
    calc
      _ = log (H.index:ℝ) +
          (F (log (((J.subgroupOf H).subgroupOf M.normalCore).index:ℝ)) +
           log (M.normalCore.index:ℝ)) := by ring
      _ ≤ _ := add_le_add le_rfl ((add_le_add le_rfl (hF H hs M hm)).trans
          (hadd (log_index_nn _) (log_index_nn _) (log_index_add hjm)))

theorem refine_of_core {F : ℝ → ℝ} (hF : CoreBound G F) (h₀ : 0 ≤ F 0)
    (hadd : ∀ {a b u : ℝ}, 0 ≤ a → 0 ≤ b → a+b ≤ u → F a + F b ≤ F u)
    (J : Subgroup G) :
    ∃ K : Subgroup G, K ≤ J ∧ K.IsSubnormal ∧ log (K.index:ℝ) ≤ F (log (J.index:ℝ)) := by
  simpa using refine_inside hF h₀ hadd J ⊤ IsSubnormal.top

/-- Natural-log bound for a quadratic primitive estimate. -/
theorem quadratic_refinement {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hF : CoreBound G (fun u => u*(c + d*u))) (J : Subgroup G) :
    ∃ K : Subgroup G, K ≤ J ∧ K.IsSubnormal ∧
      log (K.index:ℝ) ≤ log (J.index:ℝ) * (c + d * log (J.index:ℝ)) := by
  refine refine_of_core hF (by simp) ?_ J
  intro a b u ha hb hu
  have h₁ : a ≤ u := by linarith
  have h₂ : b ≤ u := by linarith
  calc
    _ ≤ a*(c + d*u) + b*(c + d*u) := add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ hd)) ha)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ hd)) hb)
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hu (add_nonneg hc (mul_nonneg hd (ha.trans h₁)))

end LogRank.Interaction.Refine
