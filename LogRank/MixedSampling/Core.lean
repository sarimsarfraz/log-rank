module

public import LogRank.MixedSampling.Spec
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Adaptive retention of nonempty differences
-/

@[expose] public section
noncomputable section
namespace LogRank.MixedSampling
open Finset
open scoped Classical

variable {I : Type} [DecidableEq I]

def seeds (S : Finset (Finset I)) : Finset (Finset I) :=
  ((S ×ˢ (insert (∅ : Finset I) S)).image fun p => p.1 \ p.2).filter Finset.Nonempty

theorem seeds_card (S : Finset (Finset I)) : (seeds S).card ≤ S.card * (S.card + 1) := by
  refine (card_filter_le ..).trans (card_image_le.trans ?_)
  rw [card_product]
  exact Nat.mul_le_mul_left _ (card_insert_le _ _)

theorem mem_seed {S : Finset (Finset I)} {U A : Finset I}
    (hU : U ∈ S) (hA : A ∈ insert ∅ S) (hn : (U \ A).Nonempty) : U \ A ∈ seeds S :=
  mem_filter.mpr ⟨mem_image.mpr ⟨(U,A),mem_product.mpr ⟨hU,hA⟩,rfl⟩,hn⟩

theorem seed_difference {S : Finset (Finset I)} {D : Finset I} (hD : D ∈ seeds S) :
    Difference S 1 D := by
  obtain ⟨hp,hn⟩ := mem_filter.mp hD
  obtain ⟨⟨U,A⟩,h,rfl⟩ := mem_image.mp hp
  obtain ⟨hU,hA⟩ := mem_product.mp h
  refine ⟨U,hU,?_⟩
  rcases mem_insert.mp hA with ha | ha
  · refine ⟨∅,empty_subset _,by simp,?_,hn⟩
    change A = ∅ at ha
    simp [ha]
  · exact ⟨{A},singleton_subset_iff.mpr ha,by simp,by simp,hn⟩

theorem Difference.mono {S : Finset (Finset I)} {k n : ℕ} {D : Finset I}
    (h : Difference S k D) (hk : k ≤ n) : Difference S n D := by
  obtain ⟨s,hs,A,hA,hk',hD,hn⟩ := h
  exact ⟨s,hs,A,hA,hk'.trans hk,hD,hn⟩

theorem Difference.remove {S : Finset (Finset I)} {k : ℕ} {D C : Finset I}
    (h : Difference S k D) (hc : C ∈ S) (hn : ¬ D ⊆ C) : Difference S (k+1) (D \ C) := by
  obtain ⟨s,hs,A,hA,hk,rfl,_⟩ := h
  refine ⟨s,hs,insert C A,insert_subset hc hA,
    (card_insert_le _ _).trans (Nat.succ_le_succ hk),?_,
    nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp hn)⟩
  ext i
  simp only [biUnion_insert, id_eq, mem_sdiff, mem_union]
  tauto

theorem Difference.nonempty {S : Finset (Finset I)} {k : ℕ} {D : Finset I}
    (h : Difference S k D) : D.Nonempty := by
  obtain ⟨_,_,_,_,_,_,hn⟩ := h
  exact hn

/-- Retain a nonempty part of a seed on which all coordinates have occurred
exactly the same number of times. A new set either covers the retained part
or leaves a smaller retained part with unchanged count. -/
def evolve (D : Finset I) : List (Finset I) → Finset I × ℕ
  | [] => (D,0)
  | A :: L =>
    if (evolve D L).1 ⊆ A then ((evolve D L).1,(evolve D L).2+1)
    else ((evolve D L).1 \ A,(evolve D L).2)

theorem evolve_subset (D : Finset I) (L : List (Finset I)) : (evolve D L).1 ⊆ D := by
  induction L with
  | nil => exact Subset.rfl
  | cons A L ih =>
    rw [evolve]
    split
    · exact ih
    · exact sdiff_subset.trans ih

theorem evolve_difference {S : Finset (Finset I)} {D : Finset I} (hD : D ∈ seeds S)
    (L : List (Finset I)) (hL : ∀ A ∈ L, A ∈ S) :
    Difference S (L.length+1) (evolve D L).1 := by
  induction L with
  | nil => exact seed_difference hD
  | cons A L ih =>
    specialize ih (fun B h => hL B (List.mem_cons_of_mem _ h))
    rw [evolve]
    split
    · exact ih.mono (Nat.le_succ _)
    · rename_i hn
      exact ih.remove (hL _ List.mem_cons_self) hn

def freq (L : List (Finset I)) (i : I) : ℕ :=
  (univ.filter fun j : Fin L.length => i ∈ L.get j).card

theorem freq_cons (A : Finset I) (L : List (Finset I)) (i : I) :
    freq (A :: L) i = (if i ∈ A then 1 else 0) + freq L i := by
  unfold freq
  rw [card_filter,card_filter]
  change (∑ j : Fin (L.length+1), if i ∈ (A :: L).get j then 1 else 0) = _
  rw [Fin.sum_univ_succ]
  by_cases h : i ∈ A <;> simp [h]

theorem freq_evolve {D : Finset I} {L : List (Finset I)} {i : I}
    (hi : i ∈ (evolve D L).1) : freq L i = (evolve D L).2 := by
  induction L with
  | nil => simp [evolve,freq]
  | cons A L ih =>
    rw [evolve] at hi ⊢
    rw [freq_cons]
    split at hi
    · rename_i hs
      rw [ite_eq_left hs, ite_eq_left (hs hi), ih hi, Nat.add_comm]
    · rename_i hs
      obtain ⟨hi,hA⟩ := mem_sdiff.mp hi
      rw [ite_eq_right hs, ite_eq_right hA, ih hi, zero_add]

def weight (L : List (Finset I)) (D : Finset I) : ℕ := 2^(evolve D L).2

theorem weight_cons (A : Finset I) (L : List (Finset I)) (D : Finset I) :
    weight (A :: L) D = weight L D + (if (evolve D L).1 ⊆ A then weight L D else 0) := by
  unfold weight
  rw [evolve]
  split
  · simp [pow_succ,Nat.mul_two]
  · simp

def potential (S : Finset (Finset I)) (L : List (Finset I)) := ∑ D ∈ seeds S, weight L D

#print axioms freq_evolve

end LogRank.MixedSampling
