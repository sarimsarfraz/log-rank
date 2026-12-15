module

public import LogRank.TransversalParity.Spec
public import LogRank.TransversalEnergy.Triples

/-!
# Every partial transversal has an odd number of completions
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

namespace Triple
variable [Fintype I] {a : I → Fin 3 → X} (ha : Function.Injective (Function.uncurry a))

def selection (a : I → Fin 3 → X) (x : I → Option (Fin 3)) :=
  (univ.filter fun p : I × Fin 3 => x p.1 = some p.2).image (Function.uncurry a)

def family (a : I → Fin 3 → X) := univ.image (selection a)

lemma selection_sub (a : I → Fin 3 → X) (x : I → Option (Fin 3)) :
    selection a x ⊆ ground a := image_subset_image (filter_subset ..)

lemma family_empty (a : I → Fin 3 → X) : ∅ ∈ family a :=
  mem_image.mpr ⟨fun _ => none,mem_univ _,by simp [selection]⟩

include ha

lemma mem_selection (x : I → Option (Fin 3)) (i : I) (t : Fin 3) :
    a i t ∈ selection a x ↔ x i = some t := by
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := mem_image.mp h
    have he' : p = (i,t) := ha he
    subst p
    exact (mem_filter.mp hp).2
  intro h
  exact mem_image.mpr ⟨(i,t),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

lemma selection_inj : Function.Injective (selection a) := by
  intro x y he
  funext i
  have hh (t : Fin 3) : x i = some t ↔ y i = some t := by
    rw [← mem_selection ha,← mem_selection ha,he]
  cases hx : x i with
  | some t => exact ((hh t).mp hx).symm
  | none =>
    cases hy : y i with
    | none => rfl
    | some t => exact hx.symm.trans ((hh t).mpr hy)

theorem family_card : (family a).card = 4 ^ Fintype.card I := by
  rw [family,card_image_of_injective _ (selection_inj ha),card_univ,Fintype.card_fun,
    Fintype.card_option,Fintype.card_fin]

lemma sub_word (x : I → Option (Fin 3)) (y : I → Fin 3) :
    selection a x ⊆ word a y ↔ ∀ i, x i = none ∨ x i = some (y i) := by
  constructor
  · intro h i
    cases hx : x i with
    | none => exact Or.inl rfl
    | some t =>
      have ht := mem_word ha (h ((mem_selection ha x i t).mpr hx))
      exact Or.inr (congrArg some ht.symm)
  intro hh z hz
  obtain ⟨⟨i,t⟩,hp,rfl⟩ := mem_image.mp hz
  have ht : x i = some t := (mem_filter.mp hp).2
  have he := (hh i).resolve_left (by simp [ht])
  rw [show t = y i from Option.some.inj (ht.symm.trans he)]
  exact word_mem a y i

theorem odd_extensions {V : Finset X} (h : V ∈ family a) :
    Odd (extensions (full a) V) := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  let f (i : I) (t : Fin 3) : ℕ := if x i = none ∨ x i = some t then 1 else 0
  have hs (i) : Odd (∑ t, f i t) := by
    cases hx : x i with
    | none => simpa [f,hx] using (show Odd (3:ℕ) from ⟨1,rfl⟩)
    | some t => simp [f,hx]
  have he : extensions (full a) (selection a x) = ∏ i, ∑ t, f i t := by
    rw [extensions,card_filter,full,sum_image (word_inj ha).injOn,Fintype.prod_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [f,prod_boole,mem_univ,true_implies,sub_word ha]
  rw [he]
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (hs i).mul ih

#print axioms family_card
#print axioms odd_extensions

end Triple

end LogRank.Transversal
