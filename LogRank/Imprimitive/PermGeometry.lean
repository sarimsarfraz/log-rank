module

public import LogRank.PermNormalizer.PrimitiveSpec

/-!
# Translates of a proper block
-/

@[expose] public section
noncomputable section
namespace LogRank.PermNormalizer
open MulAction Subgroup
open scoped Classical Pointwise

variable {D α : Type} [Group D] [MulAction D α]

lemma nontrivial_block [IsPretransitive D α] (h : ¬ IsPreprimitive D α) :
    ∃ B : Set α, IsBlock D B ∧ ¬ IsTrivialBlock B := by
  by_contra! hh
  exact h ⟨fun hb => hh _ hb⟩

lemma block_points {B : Set α} (h : ¬ IsTrivialBlock B) : B.Nontrivial := by
  exact Set.not_subsingleton_iff.mp fun hs => h (Or.inl hs)

lemma in_translate (B : Set α) (hb : B.Nonempty) [IsPretransitive D α] (x : α) :
    ∃ i : ↥(orbit D B), x ∈ i.val := by
  obtain ⟨y,hy⟩ := hb
  obtain ⟨g,rfl⟩ := exists_smul_eq D y x
  exact ⟨⟨_,mem_orbit_iff.mpr ⟨g,rfl⟩⟩,Set.smul_mem_smul_set hy⟩

lemma proper_translate {B : Set α} (hb : ¬ IsTrivialBlock B)
    (i : ↥(orbit D B)) : ¬ IsTrivialBlock i.val := by
  obtain ⟨g,hg⟩ := mem_orbit_iff.mp i.property
  exact fun hi => hb ((IsTrivialBlock.smul_iff g).mp (hg.symm ▸ hi))

lemma translated_block {B : Set α} (hb : IsBlock D B)
    (i : ↥(orbit D B)) : IsBlock D i.val := by
  obtain ⟨g,hg⟩ := mem_orbit_iff.mp i.property
  exact hg ▸ hb.translate g

theorem transitive_translate {B : Set α} (hb : IsBlock D B) (h : B.Nonempty)
    (T : Subgroup D) [IsPretransitive T α] (i j : ↥(orbit D B)) :
    ∃ t ∈ T, toPermHom D ↥(orbit D B) t i = j := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨g,hg⟩ := mem_orbit_iff.mp i.property
  obtain ⟨k,hk⟩ := mem_orbit_iff.mp j.property
  obtain ⟨t,ht⟩ := exists_smul_eq T (g • a) (k • a)
  refine ⟨t,t.property,Subtype.ext ?_⟩
  change (t:D) • i.val = j.val
  rw [← hg,← hk,← mul_smul]
  by_contra hn
  have hd := hb hn
  exact Set.disjoint_left.mp hd (Set.smul_mem_smul_set ha)
    (by rw [mul_smul]; exact ht.symm ▸ Set.smul_mem_smul_set ha)

variable [Fintype α]

lemma card_proper {B : Set α} (h : B ≠ Set.univ) : Fintype.card B < Fintype.card α := by
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,← Nat.card_eq_fintype_card,
    ← Set.ncard_univ]
  exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr h)

lemma smaller_orbit [IsPretransitive D α] {B : Set α} (hb : IsBlock D B)
    (h : ¬ IsTrivialBlock B) : Fintype.card (orbit D B) < Fintype.card α := by
  have hm : 1 < B.ncard := Set.one_lt_ncard_iff_nontrivial.mpr (block_points h)
  have ho : 0 < (orbit D B).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,mem_orbit B (1 : D)⟩
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,← Nat.card_eq_fintype_card,
    ← hb.ncard_block_mul_ncard_orbit_eq (block_points h).nonempty]
  simpa using Nat.mul_lt_mul_of_pos_right hm ho

end LogRank.PermNormalizer
