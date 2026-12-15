module
public import LogRank.Sections.Primitive

/-!
# Subnormal refinement with a bound on nonabelian simple sections

The primitive action of G modulo the normal core of M is faithful.
The log index inequality adds along the subnormal chain.
-/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

open Interaction.Refine
variable {M : Subgroup G}

lemma coatom_image (hm : IsCoatom M) (π : G →* Q) (hs : Function.Surjective π)
    (hk : π.ker ≤ M) : IsCoatom (M.map π) := by
  have he := comap_map_eq_self hk
  refine ⟨fun eq => hm.1 ?_,fun K h => comap_injective hs ?_⟩
  · rw [← he,eq,comap_top]
  have hh := (comap_lt_comap_of_surjective hs).mpr h
  rw [he] at hh
  rw [hm.2 _ hh,comap_top]

lemma faithful_image (M : Subgroup G) :
    (M.map (QuotientGroup.mk' M.normalCore)).normalCore = ⊥ := by
  let π := QuotientGroup.mk' M.normalCore
  have hs : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hk : π.ker ≤ M := by simpa [π] using M.normalCore_le
  rw [eq_bot_iff,← comap_le_comap_of_surjective hs,MonoidHom.comap_bot,QuotientGroup.ker_mk',
    normal_le_normalCore]
  exact (comap_mono (M.map π).normalCore_le).trans (comap_map_eq_self hk).le

variable [Finite G]

theorem primitive_quotient (hs : Small G B) (hb : 1 ≤ B) (hm : IsCoatom M) :
    log (M.normalCore.index:ℝ) ≤ log (M.index:ℝ) * (1 + 32*B^2*log (M.index:ℝ)) := by
  let π := QuotientGroup.mk' M.normalCore
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hk : π.ker ≤ M := by simpa [π] using M.normalCore_le
  have hh := primitive (hs.quotient M.normalCore) hb (coatom_image hm π hπ hk)
    (faithful_image M)
  rw [M.index_map_eq hπ hk] at hh
  exact hh

theorem core_bound (hs : Small G B) (hb : 1 ≤ B) :
    CoreBound G (fun u => u * (1 + 32*B^2*u)) :=
  fun H _ _ hm => primitive_quotient (hs.subgroup H) hb hm

theorem refinement (hs : Small G B) (hb : 1 ≤ B) (J : Subgroup G) :
    ∃ K : Subgroup G, K ≤ J ∧ K.IsSubnormal ∧
      log (K.index:ℝ) ≤ log (J.index:ℝ) * (1 + 32*B^2*log (J.index:ℝ)) :=
  quadratic_refinement zero_le_one (by positivity) (core_bound hs hb) J

theorem refinement_le (hs : Small G B) (hb : 1 ≤ B) (J : Subgroup G) {u : ℝ}
    (hu : log (J.index:ℝ) ≤ u) :
    ∃ K : Subgroup G, K ≤ J ∧ K.IsSubnormal ∧ log (K.index:ℝ) ≤ u * (1 + 32*B^2*u) := by
  obtain ⟨K,hK,hn,hc⟩ := refinement hs hb J
  have hh := log_natCast_nonneg J.index
  exact ⟨K,hK,hn,hc.trans (mul_le_mul hu
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by positivity))) (by positivity)
    (hh.trans hu))⟩

end LogRank.Sections
