module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Alternating groups supported on subsets
-/

@[expose] public section
noncomputable section
namespace LogRank.AltProjective
open Finset Subgroup Equiv Equiv.Perm
open scoped Classical Pointwise commutatorElement

variable {α : Type} [Fintype α] [DecidableEq α] {s t : Finset α}

/-- The alternating group supported on a prescribed subset. -/
def AA (s : Finset α) : Subgroup (alternatingGroup α) := (alternatingGroup.ofSubtype s).range

lemma mem_AA {g : alternatingGroup α} : g ∈ AA s ↔ (g : Perm α).support ⊆ s :=
  alternatingGroup.mem_range_ofSubtype_iff s g

lemma AA_mono (h : s ⊆ t) : AA s ≤ AA t :=
  fun _ hg => mem_AA.mpr ((mem_AA.mp hg).trans h)

@[simp] lemma AA_univ : AA (univ : Finset α) = ⊤ :=
  eq_top_iff.mpr fun _ _ => mem_AA.mpr (subset_univ _)

lemma AA_conj (s : Finset α) (g : alternatingGroup α) : MulAut.conj g • AA s = AA (g • s) :=
  alternatingGroup.conj_smul_range_ofSubtype s g

lemma AA_disjoint (h : Disjoint s t) : AA s ≤ centralizer (AA t : Set (alternatingGroup α)) := by
  intro g hg
  refine mem_centralizer_iff.mpr fun k hk => Subtype.ext ?_
  have hd : (k:Perm α).Disjoint (g:Perm α) :=
    disjoint_iff_disjoint_support.mpr (h.symm.mono (mem_AA.mp hk) (mem_AA.mp hg))
  exact hd.commute.eq

lemma AA_perfect (h : 5 ≤ s.card) : ⁅AA s, AA s⁆ = AA s := by
  have he : ⁅(⊤ : Subgroup (alternatingGroup s)), ⊤⁆ = ⊤ :=
    commutator_alternatingGroup_eq_top (by simpa using h)
  have hm := congrArg (Subgroup.map (alternatingGroup.ofSubtype s)) he
  rw [map_commutator, Subgroup.map_top] at hm
  exact hm

lemma AA_ne_bot (h : 3 ≤ s.card) : AA s ≠ ⊥ := by
  let _ := alternatingGroup.nontrivial_of_three_le_card (α := s) (by simpa using h)
  intro he
  obtain ⟨g,hg⟩ := exists_ne (1 : alternatingGroup s)
  have hm : alternatingGroup.ofSubtype s g ∈ AA s := ⟨g,rfl⟩
  rw [he,mem_bot] at hm
  exact hg (alternatingGroup.ofSubtype_injective (hm.trans (map_one _).symm))

lemma AA_three {H : Subgroup (alternatingGroup α)}
    (hh : ∀ g ∈ AA s, (g : Perm α).support.card = 3 → g ∈ H) : AA s ≤ H := by
  rw [AA, ← Subgroup.map_top, map_le_iff_le_comap, ← alternatingGroup.closure_isThreeCycles_eq_top,
    Subgroup.closure_le]
  intro g hg
  have h3 : (g : Perm s).IsThreeCycle := hg
  refine hh _ ⟨g,rfl⟩ ?_
  rw [alternatingGroup.coe_ofSubtype, support_ofSubtype, card_map]
  rw [Subsingleton.elim (Subtype.fintype fun x => x ∈ s) (Finset.Subtype.fintype s)]
  exact h3.card_support

lemma AA_generated {H : Subgroup (alternatingGroup α)}
    (hs : 5 ≤ s.card) (hh : ∀ t ⊆ s, t.card = 5 → AA t ≤ H) : AA s ≤ H := by
  refine AA_three fun g hg h3 => ?_
  obtain ⟨t,hgt,hts,ht⟩ := exists_subsuperset_card_eq (mem_AA.mp hg) (by omega) hs
  exact hh _ hts ht (mem_AA.mpr hgt)

end LogRank.AltProjective
