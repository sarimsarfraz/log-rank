module

public import LogRank.Transversal.Box
public import LogRank.Transversal.Difference

/-!
# Complete transversal support excludes all pairwise coefficient sign patterns
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type} [Fintype I]

variable {a : I → Fin 3 → X} (ha : Function.Injective (Function.uncurry a))
  {u v x y : I → Fin 3}

lemma word_sub (a : I → Fin 3 → X) (x : I → Fin 3) : word a x ⊆ ground a := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨(i,x i),mem_univ _,rfl⟩

lemma word_mem (a : I → Fin 3 → X) (x : I → Fin 3) (i : I) : a i (x i) ∈ word a x :=
  mem_image_of_mem _ (mem_univ i)

include ha

lemma mem_word {i : I} {j : Fin 3} (h : a i j ∈ word a x) : x i = j := by
  obtain ⟨k,_,hk⟩ := mem_image.mp h
  have he : (k,x k) = (i,j) := ha hk
  obtain rfl := congrArg Prod.fst he
  exact congrArg Prod.snd he

lemma word_card (x : I → Fin 3) : (word a x).card = Fintype.card I := by
  rw [word,card_image_of_injective,card_univ]
  exact fun i j h => congrArg Prod.fst (show (i,x i) = (j,x j) from ha h)

lemma box_card (hn : ∀ i, u i ≠ v i) :
    (word a u ∪ word a v).card = Fintype.card I + Fintype.card I := by
  rw [card_union_of_disjoint,word_card ha,word_card ha]
  refine disjoint_left.mpr ?_
  intro z hu hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact hn i (mem_word ha hv).symm

lemma opposite_of_union (hn : ∀ i, u i ≠ v i)
    (he : word a x ∪ word a y = word a u ∪ word a v) :
    Opposite u v x y := by
  intro i
  have hu := mem_union.mp (he.symm ▸ (show a i (u i) ∈ word a u ∪ word a v from
    mem_union_left _ (word_mem a u i)))
  have hv := mem_union.mp (he.symm ▸ (show a i (v i) ∈ word a u ∪ word a v from
    mem_union_right _ (word_mem a v i)))
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact False.elim (hn i ((mem_word ha hu).symm.trans (mem_word ha hv)))
  · exact Or.inl ⟨mem_word ha hu,mem_word ha hv⟩
  · exact Or.inr ⟨mem_word ha hv,mem_word ha hu⟩
  · exact False.elim (hn i ((mem_word ha hu).symm.trans (mem_word ha hv)))

omit ha in
lemma sign_add (b c : Bit) : sign (b+c) = sign b * sign c := by
  rcases bit_cases b with rfl|rfl <;> rcases bit_cases c with rfl|rfl <;>
    simp [sign,CharTwo.add_self_eq_zero]

omit ha in
lemma product_positive (c : Finset X → ℝ) {e : (I → Fin 3) → Bit}
    (hs : ∀ z, 0 < sign (e z) * c (word a z)) (x y : I → Fin 3) :
    0 < sign (e x + e y) * (c (word a x) * c (word a y)) := by
  rw [sign_add,mul_mul_mul_comm]
  exact mul_pos (hs x) (hs y)

omit ha in
theorem obstruction : Obstruction := by
  intro I X _ _ a ha c lo hi hvalue hdeg htop
  rintro ⟨e,he,hs⟩
  obtain ⟨u,v,hne,hbox⟩ := box_parity e he
  let S := word a u ∪ word a v
  have hsub : S ⊆ ground a := union_subset (word_sub a u) (word_sub a v)
  have hc : S.card = Fintype.card I + Fintype.card I := box_card ha hne
  have hi' : 0 < Fintype.card I := Fintype.card_pos
  have hn : S.Nonempty := card_pos.mp (by omega)
  have hz : c S = 0 := by
    by_contra hh
    have := hdeg S hsub hh
    omega
  have hall := cancel S c hn hz (fun _ hZ => hvalue _ (hZ.trans hsub))
  let σ := sign (e u + e v)
  have hpos : 0 < σ * ∑ B ∈ pairs S, contribution S c B := by
    rw [mul_sum]
    refine sum_pos' ?_ ?_
    · rintro ⟨U,V⟩ h
      obtain ⟨hU,hV⟩ := mem_product.mp h
      have hu : U ⊆ ground a := (mem_powerset.mp hU).trans hsub
      have hv : V ⊆ ground a := (mem_powerset.mp hV).trans hsub
      change 0 ≤ σ * (if U ∪ V = S then c U * c V else 0)
      split_ifs with hbox'
      · by_cases h₁ : c U = 0
        · simp [h₁]
        by_cases h₂ : c V = 0
        · simp [h₂]
        have hdU := hdeg _ hu h₁
        have hdV := hdeg _ hv h₂
        have hh := card_union_le U V
        rw [hbox'] at hh
        obtain ⟨x,rfl⟩ := htop _ hu h₁ (by omega)
        obtain ⟨y,rfl⟩ := htop _ hv h₂ (by omega)
        have he' := hbox x y (opposite_of_union ha hne hbox')
        unfold σ
        rw [← he']
        exact (product_positive c hs x y).le
      · simp
    refine ⟨(word a u,word a v),mem_product.mpr
      ⟨mem_powerset.mpr subset_union_left,mem_powerset.mpr subset_union_right⟩,?_⟩
    change 0 < σ * (if word a u ∪ word a v = S then c (word a u) * c (word a v) else 0)
    rw [ite_eq_left (show word a u ∪ word a v = S from rfl)]
    exact product_positive c hs u v
  rw [hall,mul_zero] at hpos
  exact lt_irrefl _ hpos

#print axioms obstruction

end LogRank.Transversal
