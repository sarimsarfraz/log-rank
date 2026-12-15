module

public import LogRank.TransversalEnergy.Spec
public import LogRank.Transversal.Obstruction

/-!
# Incidence of partial transversals with sets of size at most d
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

namespace Triple

variable [Fintype I]

def full (a : I → Fin 3 → X) := univ.image (word a)

def shadow (a : I → Fin 3 → X) :=
  (full a).biUnion fun U => U.powersetCard (Fintype.card I - 1)

variable {a : I → Fin 3 → X} (ha : Function.Injective (Function.uncurry a))
  {U V : Finset X}

lemma full_mem (a : I → Fin 3 → X) (x : I → Fin 3) : word a x ∈ full a :=
  mem_image_of_mem _ (mem_univ _)

lemma in_shadow (h : V ∈ shadow a) :
    ∃ x : I → Fin 3, V ⊆ word a x ∧ V.card = Fintype.card I - 1 := by
  obtain ⟨W,hw,hv⟩ := mem_biUnion.mp h
  obtain ⟨x,_,rfl⟩ := mem_image.mp hw
  exact ⟨x,mem_powersetCard.mp hv⟩

lemma shadow_sub (a : I → Fin 3 → X) :
    shadow a ⊆ (ground a).powersetCard (Fintype.card I - 1) := by
  intro V hV
  obtain ⟨x,hx,hc⟩ := in_shadow hV
  exact mem_powersetCard.mpr ⟨hx.trans (word_sub a x),hc⟩

include ha

lemma word_inj : Function.Injective (word a) := by
  intro x y he
  exact funext fun i => mem_word ha (he ▸ word_mem a y i : a i (y i) ∈ word a x)

lemma full_card : (full a).card = 3^(Fintype.card I) := by
  rw [full,card_image_of_injective _ (word_inj ha),card_univ,Fintype.card_fun,Fintype.card_fin]

variable [Nonempty I]

lemma extend (h : V ∈ shadow a) :
    ∃ i : I, (∀ j, a i j ∉ V) ∧
      (∀ U ∈ full a, V ⊆ U → ∃ j, U = insert (a i j) V) ∧
      (∀ j : Fin 3, insert (a i j) V ∈ full a) ∧
      ∀ k : I, k ≠ i → ∃ j : Fin 3, a k j ∈ V := by
  obtain ⟨x,hx,hc⟩ := in_shadow h
  have hp : 0 < Fintype.card I := Fintype.card_pos
  obtain ⟨u,hu,he⟩ := exists_eq_insert_iff.mpr
    (show V ⊆ word a x ∧ V.card + 1 = (word a x).card from
      ⟨hx,by rw [word_card ha x]; omega⟩)
  obtain ⟨i,_,hui⟩ := mem_image.mp (show u ∈ word a x by rw [← he]; exact mem_insert_self ..)
  change a i (x i) = u at hui
  subst u
  have hmiss (j : Fin 3) : a i j ∉ V := by
    intro hj
    have hh : x i = j := mem_word ha (hx hj)
    exact hu (hh.symm ▸ hj)
  have hrest (k : I) (hk : k ≠ i) : a k (x k) ∈ V := by
    have hm := word_mem a x k
    rw [← he] at hm
    exact (mem_insert.mp hm).resolve_left fun h => hk (congrArg Prod.fst
      (show (k,x k) = (i,x i) from ha h))
  refine ⟨i,hmiss,?_,?_,fun k hk => ⟨_,hrest k hk⟩⟩
  · intro U hU hv
    obtain ⟨y,_,rfl⟩ := mem_image.mp hU
    refine ⟨y i,Eq.symm (eq_of_subset_of_card_le (insert_subset (word_mem a y i) hv) ?_)⟩
    rw [word_card ha y,card_insert_of_notMem (hmiss _)]
    omega
  intro j
  let y := Function.update x i j
  have hyg : word a y ⊆ insert (a i j) V := by
    intro z hz
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    by_cases hk : k = i
    · subst k
      simp [y]
    rw [show y k = x k from Function.update_of_ne hk _ _]
    exact mem_insert_of_mem (hrest k hk)
  have hEq := eq_of_subset_of_card_le hyg (by
    rw [word_card ha y,card_insert_of_notMem (hmiss _)]
    omega)
  exact hEq ▸ full_mem a y

lemma three (h : V ∈ shadow a) : extensions (full a) V = 3 := by
  obtain ⟨i,hmiss,honly,hall,_⟩ := extend ha h
  let w (j : Fin 3) := insert (a i j) V
  have he : (full a).filter (fun U => V ⊆ U) = univ.image w := by
    ext U
    constructor
    · intro hU
      obtain ⟨hu,hv⟩ := mem_filter.mp hU
      obtain ⟨j,rfl⟩ := honly _ hu hv
      exact mem_image_of_mem w (mem_univ j)
    intro hU
    obtain ⟨j,_,rfl⟩ := mem_image.mp hU
    exact mem_filter.mpr ⟨hall j,subset_insert ..⟩
  have hi : Function.Injective w := by
    intro j k h
    have hm : a i j ∈ w k := h ▸ (show a i j ∈ w j from mem_insert_self ..)
    exact congrArg Prod.snd (show (i,j) = (i,k) from ha ((mem_insert.mp hm).resolve_right (hmiss j)))
  rw [extensions,he,card_image_of_injective _ hi,card_fin]

/-- A nontransversal with a shadow face can only repair one duplicated
coordinate. Each of its shadow faces omits one of those two labels. -/
theorem two (hs : U ⊆ ground a) (hd : U.card ≤ Fintype.card I) (hu : U ∉ full a) :
    ((shadow a).filter fun V => V ⊆ U).card ≤ 2 := by
  by_cases h : ((shadow a).filter fun V => V ⊆ U).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]; omega
  obtain ⟨V,hv⟩ := h
  obtain ⟨hv,hvU⟩ := mem_filter.mp hv
  obtain ⟨_,_,hc⟩ := in_shadow hv
  by_cases hh : U.card ≤ Fintype.card I - 1
  · apply le_trans (b := 1) _ (by decide)
    apply card_le_one.mpr
    intro W hW B hB
    obtain ⟨hW,h₁⟩ := mem_filter.mp hW
    obtain ⟨hB,h₂⟩ := mem_filter.mp hB
    obtain ⟨_,_,hw⟩ := in_shadow hW
    obtain ⟨_,_,hb⟩ := in_shadow hB
    exact (eq_of_subset_of_card_le h₁ (by omega)).trans (eq_of_subset_of_card_le h₂ (by omega)).symm
  obtain ⟨i,_,_,hall,hrest⟩ := extend ha hv
  obtain ⟨z,hz,he⟩ := exists_eq_insert_iff.mpr
    (show V ⊆ U ∧ V.card + 1 = U.card from ⟨hvU,by omega⟩)
  have hzU : z ∈ U := he ▸ (show z ∈ insert z V from mem_insert_self ..)
  obtain ⟨⟨j,t⟩,_,hjt⟩ := mem_image.mp (hs hzU)
  change a j t = z at hjt
  subst z
  have hji : j ≠ i := by
    rintro rfl
    exact hu (he ▸ hall t)
  obtain ⟨s,hjs⟩ := hrest j hji
  have hsU := hvU hjs
  refine (card_le_card (t := {U.erase (a j t),U.erase (a j s)}) ?_).trans card_le_two
  intro W hW
  obtain ⟨hW,hw⟩ := mem_filter.mp hW
  obtain ⟨x,hx,hc'⟩ := in_shadow hW
  have omit_label (u : Fin 3) (hU : a j u ∈ U) (hn : a j u ∉ W) :
      W = U.erase (a j u) :=
    eq_of_subset_of_card_le (subset_erase.mpr ⟨hw,hn⟩)
      (by rw [card_erase_of_mem hU]; omega)
  by_cases hm : a j t ∈ W
  · have hn : a j s ∉ W := by
      intro ha'
      have heq : t = s := (mem_word ha (hx hm)).symm.trans (mem_word ha (hx ha'))
      exact hz (heq.symm ▸ hjs)
    exact mem_insert_of_mem (mem_singleton.mpr (omit_label s hsU hn))
  exact mem_insert.mpr (Or.inl (omit_label t hzU hm))

#print axioms three
#print axioms two

end Triple

end LogRank.Transversal
