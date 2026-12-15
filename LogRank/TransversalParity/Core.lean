module

public import LogRank.TransversalParity.Nine

/-!
# Counting partial transversals with several missing positions
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

namespace Triple
variable [Fintype I] {a : I → Fin 3 → X} (ha : Function.Injective (Function.uncurry a))
  {V : Finset X}

/-- Nonempty partial transversals with more than s unfilled positions. -/
def core (a : I → Fin 3 → X) (s : ℕ) :=
  (family a).filter fun V => V.Nonempty ∧ V.card + s < Fintype.card I

lemma family_sub (h : V ∈ family a) : V ⊆ ground a := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact selection_sub _ _

include ha

lemma selection_card (x : I → Option (Fin 3)) :
    (selection a x).card = (univ.filter fun i => x i ≠ none).card := by
  unfold selection
  rw [card_image_of_injective _ ha]
  exact card_bij (fun p _ => p.1)
    (by intro p hp; exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hp).2]; simp⟩)
    (by
      intro p hp q hq he
      apply Prod.ext he
      exact Option.some.inj ((mem_filter.mp hp).2.symm.trans
        ((congrArg x he).trans (mem_filter.mp hq).2)))
    (by
      intro i hi
      obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hi).2
      exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩)

lemma completions (h : V ∈ family a) :
    V.card ≤ Fintype.card I ∧ extensions (full a) V = 3^(Fintype.card I - V.card) := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  rw [selection_card ha]
  refine ⟨card_le_univ _,?_⟩
  let f (i : I) (t : Fin 3) : ℕ := if x i = none ∨ x i = some t then 1 else 0
  have hs (i) : (∑ t, f i t) = if x i = none then 3 else 1 := by
    cases hx : x i <;> simp [f,hx]
  have he : extensions (full a) (selection a x) = ∏ i, ∑ t, f i t := by
    rw [extensions,card_filter,full,sum_image (word_inj ha).injOn,Fintype.prod_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [f,prod_boole,mem_univ,true_implies,sub_word ha]
  have hm := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => x i = none)
  rw [card_univ] at hm
  rw [he,prod_congr rfl (fun i _ => hs i),← prod_filter,prod_const]
  congr 1
  simp only [ne_eq]
  omega

lemma few {j : ℕ} (hj : j ≤ Fintype.card I) :
    ((family a).filter (fun V => V.card + j = Fintype.card I)).card * 3^j ≤
      3^(Fintype.card I) * (Fintype.card I).choose j := by
  let H := (family a).filter fun V => V.card+j = Fintype.card I
  have he (V) (hv : V ∈ H) : extensions (full a) V = 3^j := by
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    rw [(completions ha hv).2,show Fintype.card I - V.card = j by omega]
  have hh (U) (hu : U ∈ full a) :
      (H.filter fun V => V ⊆ U).card ≤ (Fintype.card I).choose j := by
    have hs : (H.filter fun V => V ⊆ U) ⊆ U.powersetCard (Fintype.card I - j) := by
      intro V hv
      obtain ⟨hv,hu⟩ := mem_filter.mp hv
      exact mem_powersetCard.mpr ⟨hu,by have := (mem_filter.mp hv).2; omega⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    apply (card_le_card hs).trans
    rw [card_powersetCard,word_card ha,Nat.choose_symm hj]
  calc
    _ = ∑ V ∈ H, extensions (full a) V := by
      rw [sum_congr rfl he,sum_const,smul_eq_mul]
    _ = ∑ U ∈ full a, (H.filter fun V => V ⊆ U).card := by
      simp only [extensions,card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ full a, (Fintype.card I).choose j := sum_le_sum hh
    _ = _ := by rw [sum_const,smul_eq_mul,full_card ha]

lemma core_start :
    4^(Fintype.card I) - 1 ≤ (core a 0).card + 3^(Fintype.card I) := by
  let H := (family a).filter fun V => V.card + 0 = Fintype.card I
  have hh : H.card ≤ 3^(Fintype.card I) := by simpa [H] using few ha (Nat.zero_le _)
  have hs : (family a).erase ∅ ⊆ core a 0 ∪ H := by
    intro V hv
    obtain ⟨hn,hv⟩ := mem_erase.mp hv
    rcases lt_or_eq_of_le (completions ha hv).1 with hk|hk
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,nonempty_iff_ne_empty.mpr hn,hk⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hv,hk⟩)
  have := (card_le_card hs).trans (card_union_le ..)
  rw [card_erase_of_mem (family_empty _),family_card ha] at this
  omega

lemma core_step {j : ℕ} (hj : j+1 ≤ Fintype.card I) :
    (core a j).card * 3^(j+1) ≤ (core a (j+1)).card * 3^(j+1) +
      3^(Fintype.card I) * (Fintype.card I).choose (j+1) := by
  let H := (family a).filter fun V => V.card+(j+1) = Fintype.card I
  have hs : core a j ⊆ core a (j+1) ∪ H := by
    intro V hv
    obtain ⟨hv,hn,hk⟩ := mem_filter.mp hv
    rcases lt_or_eq_of_le (show V.card+(j+1) ≤ Fintype.card I by omega) with hl|hl
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,hn,hl⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hv,hl⟩)
  apply (Nat.mul_le_mul_right _ ((card_le_card hs).trans (card_union_le ..))).trans
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (few ha hj) _

#print axioms core_start
#print axioms core_step
end Triple

end LogRank.Transversal
