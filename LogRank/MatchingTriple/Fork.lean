module

public import LogRank.MatchingTriple.Base

/-!
# A doubled color at every nonrainbow vertex
-/

@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E V' E' : Type}

namespace Triple

variable {G : Network V E} {P Q A : Finset E} {M : Fin 3 → Finset E}

/-- A doubled edge e and the other edge at each endpoint. The single
edges can coincide, including the case where all three colors agree.
Otherwise a and b are disjoint, since they share a color. -/
structure Fork (G : Network V E) (P : Finset E) where
  v : V
  w : V
  e : E
  a : E
  b : E
  ne : v ≠ w
  pair : G.ends e = {v,w}
  va : v ∈ G.ends a
  wb : w ∈ G.ends b
  he : e ∈ P
  ha : a ∈ P
  hb : b ∈ P
  apart : a ≠ b → Disjoint (G.ends a) (G.ends b)
  left : ∀ c ∈ P, v ∈ G.ends c → c = e ∨ c = a
  right : ∀ c ∈ P, w ∈ G.ends c → c = e ∨ c = b

variable [Fintype E] [Fintype V]

omit [Fintype V] [Fintype E] in
lemma third {i j : Fin 3} (h : i ≠ j) :
    ∃ k : Fin 3, ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by
  have h₁ : ((univ : Finset (Fin 3)) \ {i,j}).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair h]
  obtain ⟨k,hk⟩ := card_eq_one.mp h₁
  refine ⟨k,fun l => ?_⟩
  by_cases hl : l ∈ ({i,j} : Finset (Fin 3))
  · have : l = i ∨ l = j := by simpa using hl
    tauto
  exact Or.inr (Or.inr (mem_singleton.mp (hk ▸ mem_sdiff.mpr ⟨mem_univ l,hl⟩)))

omit [Fintype V] in
lemma paired (q : Fork G P) (hA : IsPerfect G A) (hs : A ⊆ P) :
    q.a ∈ A ↔ q.b ∈ A := by
  by_cases h : q.a = q.b
  · rw [h]
  have h' := disjoint_left.mp (q.apart h)
  have he₁ : q.v ∈ G.ends q.e := by rw [q.pair]; simp
  have he₂ : q.w ∈ G.ends q.e := by rw [q.pair]; simp
  constructor
  · intro ha
    obtain ⟨c,hc⟩ := card_eq_one.mp (hA q.w)
    obtain ⟨hc,hw⟩ := mem_inter.mp (show c ∈ A ∩ incident G q.w by rw [hc]; simp)
    obtain rfl|he := q.right c (hs hc) (incident_iff.mp hw)
    · have hh := at_most_one hA ha hc q.va he₁
      exact (h' (hh.symm ▸ he₂) q.wb).elim
    exact he ▸ hc
  intro hb
  obtain ⟨c,hc⟩ := card_eq_one.mp (hA q.v)
  obtain ⟨hc,hv⟩ := mem_inter.mp (show c ∈ A ∩ incident G q.v by rw [hc]; simp)
  obtain rfl|he := q.left c (hs hc) (incident_iff.mp hv)
  · have hh := at_most_one hA hb hc q.wb he₂
    exact (h' q.va (hh.symm ▸ he₁)).elim
  exact he ▸ hc

lemma exists_fork (hm : ∀ i, IsPerfect G (M i)) {v : V} (hr : v ∉ rainbow G M) :
    Nonempty (Fork G (palette M)) := by
  choose pick hp using fun (x : V) (i : Fin 3) => card_eq_one.mp (hm i x)
  have hm' (x : V) (i) : pick x i ∈ M i ∧ x ∈ G.ends (pick x i) := by
    have h : pick x i ∈ M i ∩ incident G x := by rw [hp]; exact mem_singleton_self _
    exact ⟨(mem_inter.mp h).1,incident_iff.mp (mem_inter.mp h).2⟩
  have he (x : V) : palette M ∩ incident G x = univ.image (pick x) := by
    ext c
    constructor
    · intro hc
      obtain ⟨hm,hx⟩ := mem_inter.mp hc
      obtain ⟨i,hi⟩ := palette_iff.mp hm
      have : c ∈ M i ∩ incident G x := mem_inter.mpr ⟨hi,hx⟩
      rw [hp] at this
      exact mem_image.mpr ⟨i,mem_univ _,(mem_singleton.mp this).symm⟩
    intro hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact mem_inter.mpr ⟨used M i (hm' x i).1,incident_iff.mpr (hm' x i).2⟩
  have hn : ¬ Function.Injective (pick v) := by
    intro hi
    apply hr
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (palette M ∩ incident G v).card = 3
    rw [he,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i,j,hij,hne⟩ := hn
  obtain ⟨k,hk⟩ := third hne
  let e := pick v i
  obtain ⟨w,hw,hvw⟩ := other (hm' v i).2
  have hw₁ : w ∈ G.ends e := by unfold e; rw [hvw]; simp
  have hwi : pick w i = e :=
    at_most_one (hm i) (hm' w i).1 (hm' v i).1 (hm' w i).2 hw₁
  have hwj : pick w j = e :=
    at_most_one (hm j) (hm' w j).1 (by unfold e; rw [hij]; exact (hm' v j).1)
      (hm' w j).2 hw₁
  refine ⟨v,w,e,pick v k,pick w k,hw,hvw,(hm' v k).2,(hm' w k).2,
    used M i (hm' v i).1,used M k (hm' v k).1,used M k (hm' w k).1,
    disjoint_of_ne (hm k) (hm' v k).1 (hm' w k).1,?_,?_⟩
  · intro c hc hv
    have h : c ∈ univ.image (pick v) := by rw [← he]; exact mem_inter.mpr ⟨hc,incident_iff.mpr hv⟩
    obtain ⟨l,_,rfl⟩ := mem_image.mp h
    rcases hk l with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inl hij.symm
    exact Or.inr rfl
  intro c hc hv
  have h : c ∈ univ.image (pick w) := by rw [← he]; exact mem_inter.mpr ⟨hc,incident_iff.mpr hv⟩
  obtain ⟨l,_,rfl⟩ := mem_image.mp h
  rcases hk l with rfl|rfl|rfl
  · exact Or.inl hwi
  · exact Or.inl hwj
  exact Or.inr rfl

#print axioms exists_fork

end Triple

end LogRank.Matching
