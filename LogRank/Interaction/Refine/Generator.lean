module
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Short relative generating sets

Starting at any B ≤ A, each new generator not already in the
generated subgroup doubles its order. The groups need not be abelian.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Refine
open Subgroup Finset Real
open scoped Classical

variable {G : Type} [Group G] [Finite G]

theorem rel_pos (H K : Subgroup G) : 0 < H.relIndex K :=
  index_pos (H := H.subgroupOf K)

theorem rel_two {H K : Subgroup G} (h : H < K) : 2 ≤ H.relIndex K := by
  have hn : H.relIndex K ≠ 1 := fun e => h.not_ge (relIndex_eq_one.mp e)
  have hp : 0 < H.relIndex K := rel_pos _ _
  omega

theorem relative_generators {A B : Subgroup G} (hb : B ≤ A) :
    ∃ S : Finset G, (S : Set G) ⊆ A ∧ A ≤ closure (S : Set G) ⊔ B ∧
      2^S.card ≤ B.relIndex A := by
  let _ := Fintype.ofFinite G
  let H (S : Finset G) := closure (S : Set G) ⊔ B
  let T := univ.filter (fun S : Finset G => (S : Set G) ⊆ A ∧ 2^S.card ≤ B.relIndex (H S))
  have ht : T.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simp [H]
  obtain ⟨S,hS,hmax⟩ := T.exists_max_image Finset.card ht
  obtain ⟨hs,hc⟩ := (mem_filter.mp hS).2
  have he : H S ≤ A := sup_le ((closure_le _).mpr hs) hb
  refine ⟨S,hs,?_,hc.trans (relIndex_le_of_le_right he (rel_pos _ _).ne')⟩
  by_contra h
  obtain ⟨a,ha,hn⟩ := Set.not_subset.mp (show ¬ (A : Set G) ⊆ H S from h)
  have hu : H S < H (insert a S) := by
    refine lt_of_le_not_ge
      (sup_le_sup_right (Subgroup.closure_mono (coe_subset.mpr (subset_insert _ _))) B) ?_
    intro hle
    apply hn
    exact hle ((show closure (↑(insert a S) : Set G) ≤ H (insert a S) from le_sup_left)
      (subset_closure (mem_coe.mpr (mem_insert_self _ _))))
  have hx : a ∉ S := fun hm => hn
    ((show closure (S : Set G) ≤ H S from le_sup_left) (subset_closure hm))
  have hu' : insert a S ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · rw [coe_insert]
      exact Set.insert_subset ha hs
    rw [card_insert_of_notMem hx,pow_succ,
      ← relIndex_mul_relIndex B (H S) _ le_sup_right hu.le]
    exact Nat.mul_le_mul hc (rel_two hu)
  have := hmax _ hu'
  rw [card_insert_of_notMem hx] at this
  omega

theorem log_generator_count {a b : ℕ} (h : 2^a ≤ b) : (a:ℝ) ≤ 2 * log (b:ℝ) := by
  have hh := log_le_log (by positivity : 0 < (2:ℝ)^a)
    (show (2:ℝ)^a ≤ b by exact_mod_cast h)
  rw [log_pow] at hh
  have h2 := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have ha := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg a)
  linarith

theorem rel_le_index (M A : Subgroup G) : M.relIndex A ≤ M.index := by
  rw [← relIndex_top_right M]
  exact relIndex_le_of_le_right le_top (rel_pos _ _).ne'

theorem short_generators (M A : Subgroup G) :
    ∃ S : Finset G, (S : Set G) ⊆ A ∧ A ≤ closure (S : Set G) ⊔ (M ⊓ A) ∧
      (S.card:ℝ) ≤ 2 * log (M.index:ℝ) := by
  obtain ⟨S,hs,he,hc⟩ := relative_generators (show M ⊓ A ≤ A from inf_le_right)
  rw [inf_relIndex_right] at hc
  exact ⟨S,hs,he,log_generator_count (hc.trans (rel_le_index M A))⟩

end LogRank.Interaction.Refine
