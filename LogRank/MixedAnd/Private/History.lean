module
public import LogRank.MixedAnd.Catalog
public import LogRank.MixedAnd.Private.State

/-!
# One side of the private deletion process

A partial tuple is witnessed at round k+1 minus its size. A survivor
ensures that the corresponding previous-round restriction is large.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd.Private
open Finset Function
open scoped Classical

variable {I X J : Type} {S : Finset (Finset I)}

structure Side (I X : Type) where
  base : Finset X
  hit : Finset I → X → Prop
  large : Finset X → Prop

variable [DecidableEq I] [Fintype J] [DecidableEq J]

def entry (a : J → S) (j : J) := (a j).val

def names (E : Finset J) (a : J → S) := (E.image (entry a)).toList

omit [DecidableEq J] in
lemma names_mem (E : Finset J) (a : J → S) :
    names E a ∈ words S (Fintype.card J) := by
  apply mem_words
  · intro s hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_toList.mp hs)
    exact (a j).property
  rw [names,length_toList]
  exact card_image_le.trans (card_le_univ _)

namespace Side
variable (D : Side I X)

def accepts (L : List (Finset I)) (x : X) := ∀ s ∈ L, D.hit s x

def pool (S : Finset (Finset I)) (k r : ℕ) :=
  remain D.base (words S k) D.accepts D.large r

def seen (E : Finset J) (a : J → S) : Prop :=
  ∃ x ∈ D.pool S (Fintype.card J) (Fintype.card J + 1 - E.card),
    ∀ j ∈ E, D.hit (entry a j) x

def prior (E : Finset J) (a : J → S) :=
  cut D.accepts (D.pool S (Fintype.card J) (Fintype.card J - E.card)) (names E a)

omit [Fintype J] [DecidableEq J] in
lemma accepts_names {E : Finset J} {a : J → S} {x : X} :
    D.accepts (names E a) x ↔ ∀ j ∈ E, D.hit (entry a j) x := by
  constructor
  · exact fun h j hj => h _ (mem_toList.mpr (mem_image_of_mem _ hj))
  intro h s hs
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_toList.mp hs)
  exact h j hj

omit [DecidableEq I] [DecidableEq J] in
lemma start (h : (D.pool S (Fintype.card J) (Fintype.card J + 1)).Nonempty)
    (a : J → S) : D.seen ∅ a := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,by simpa,by simp⟩

omit [DecidableEq J] in
lemma prior_large {E : Finset J} {a : J → S} (h : D.seen E a) : D.large (D.prior E a) := by
  obtain ⟨x,hx,hh⟩ := h
  have hr : Fintype.card J + 1 - E.card = Fintype.card J - E.card + 1 := by
    have := card_le_univ E
    omega
  rw [hr] at hx
  exact survive (words S (Fintype.card J)) D.accepts D.large hx (names_mem E a)
    (D.accepts_names.mpr hh)

omit [DecidableEq I] in
lemma unchanged {E : Finset J} {j : J} (hj : j ∉ E) {a : J → S} {s : S}
    (h : D.seen E (update a j s)) : D.seen E a := by
  obtain ⟨x,hx,hh⟩ := h
  refine ⟨x,hx,fun k hk => ?_⟩
  have hn : k ≠ j := fun e => hj (e ▸ hk)
  simpa only [entry,update_of_ne hn] using hh k hk

lemma extend {E : Finset J} {j : J} (hj : j ∉ E) {a : J → S} {s : S}
    (h : s.val ∉ missing S (D.prior E a) D.hit) : D.seen (insert j E) (update a j s) := by
  have hn : ¬∀ x ∈ D.prior E a, ¬D.hit s.val x :=
    fun he => h (mem_missing.mpr ⟨s.property,he⟩)
  push Not at hn
  obtain ⟨x,hx,hs⟩ := hn
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  refine ⟨x,?_,fun k hk => ?_⟩
  · rw [card_insert_of_notMem hj,Nat.add_sub_add_right]
    exact hx
  rcases mem_insert.mp hk with rfl|hk
  · simpa only [entry,update_self]
  have hne : k ≠ j := fun e => hj (e ▸ hk)
  simpa only [entry,update_of_ne hne] using D.accepts_names.mp hh k hk

omit [DecidableEq I] [DecidableEq J] in
lemma last {a : J → S} (h : D.seen univ a) :
    ∃ x ∈ D.base, ∀ j, D.hit (entry a j) x := by
  obtain ⟨x,hx,hh⟩ := h
  exact ⟨x,remain_le _ _ _ _ hx,fun j => hh j (mem_univ _)⟩

omit [DecidableEq J] in
lemma last_large {a : J → S} (h : D.seen univ a) (E : Finset J) :
    ∃ U, D.large U ∧ ∀ x ∈ U, ∀ j ∈ E, D.hit (entry a j) x := by
  obtain ⟨x,hx,hh⟩ := h
  rw [card_univ,Nat.add_sub_cancel_left] at hx
  have ha : D.accepts (names E a) x :=
    D.accepts_names.mpr fun j _ => hh j (mem_univ _)
  refine ⟨_,survive (words S (Fintype.card J)) D.accepts D.large
    (r := 0) hx (names_mem E a) ha,?_⟩
  exact fun z hz => D.accepts_names.mp (mem_filter.mp hz).2

end Side
end LogRank.MixedAnd.Private
