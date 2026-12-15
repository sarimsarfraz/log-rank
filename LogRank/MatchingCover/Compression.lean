module
public import LogRank.MatchingCover.CompressionClass

/-!
# Polynomially many perfect-matching edge predicates

Assuming the bound for triples of perfect matchings, the predicates
of usable edges have representatives among at most 40r⁵+2r+1 actual
edges. This works for a loopless multigraph with parallel edges.
-/

@[expose] public section
noncomputable section
namespace LogRank.MatchingCover
open Finset Matching
open scoped Classical

variable {V E : Type} [Fintype E]

namespace Compression

private def names (D : Finset E) : Finset (Option (E × Bool)) :=
  insert none ((D ×ˢ univ).image some)

omit [Fintype E] in
private lemma names_card (D : Finset E) : (names D).card ≤ 2*D.card + 1 := by
  refine (card_insert_le ..).trans (Nat.succ_le_succ (card_image_le.trans ?_))
  rw [card_product,card_univ,Fintype.card_bool,mul_comm]

private def reads {G : Network V E} (c : Option (E × Bool)) (M : PM G) :=
  match c with
  | none => True
  | some (j,true) => j ∈ M.val
  | some (j,false) => j ∉ M.val

private def represents (G : Network V E) (e : E) (c : Option (E × Bool)) :=
  ∀ M : PM G, e ∈ M.val ↔ reads c M

variable [Fintype V] (G : Network V E)

private lemma has_name {D : Finset E} (hd : Determines G D) {e : E} (hu : usable G e) :
    ∃ c ∈ names (near G ∪ D), represents G e c := by
  rcases constant_or_related G hd hu with h | ⟨j,hj,h|h⟩
  · exact ⟨none,mem_insert_self ..,fun M => iff_true_intro (h M)⟩
  · exact ⟨some (j,true),mem_insert_of_mem
      (mem_image_of_mem _ (mem_product.mpr ⟨hj,mem_univ _⟩)),h⟩
  exact ⟨some (j,false),mem_insert_of_mem
    (mem_image_of_mem _ (mem_product.mpr ⟨hj,mem_univ _⟩)),h⟩

theorem precise (h : TripleBound) :
    ∃ K : Finset E, K.card ≤ 40*(rank G)^5 + 2*rank G + 1 ∧
      (∀ j ∈ K, usable G j) ∧ ∀ e, usable G e → ∃ j ∈ K, Agree G e j := by
  obtain ⟨D,hc,hd⟩ := columns G
  let C := (names (near G ∪ D)).filter fun c => ∃ e, usable G e ∧ represents G e c
  have hex (c : C) : ∃ e, usable G e ∧ represents G e c.val := (mem_filter.mp c.property).2
  choose f hf hrep using hex
  refine ⟨univ.image f,?_,?_,?_⟩
  · refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_coe]
    refine (card_filter_le ..).trans ((names_card _).trans ?_)
    have h' := (card_union_le (near G) D).trans (Nat.add_le_add (card_near G h) hc.le)
    omega
  · intro j hj
    obtain ⟨c,_,rfl⟩ := mem_image.mp hj
    exact hf c
  intro e he
  obtain ⟨c,hc,hr⟩ := has_name G hd he
  let a : C := ⟨c,mem_filter.mpr ⟨hc,e,he,hr⟩⟩
  exact ⟨f a,mem_image_of_mem _ (mem_univ _),fun M => (hr M).trans (hrep a M).symm⟩

end Compression

/-- Compression by actual edge names, conditional only on the triple
bound for three perfect matchings. -/
theorem compress (h : TripleBound) {V E : Type} [Fintype V] [Fintype E] (G : Network V E) :
    ∃ K : Finset E, K.card ≤ 50*(2+rank G)^5 ∧
      ∀ e, (∃ M, IsPerfect G M ∧ e ∈ M) →
        ∃ j ∈ K, ∀ M, IsPerfect G M → (e ∈ M ↔ j ∈ M) := by
  obtain ⟨K,hc,_,he⟩ := Compression.precise G h
  refine ⟨K,hc.trans ?_,?_⟩
  · ring_nf
    omega
  rintro e ⟨M,hM,hm⟩
  obtain ⟨j,hj,hr⟩ := he e ⟨⟨M,hM⟩,hm⟩
  exact ⟨j,hj,fun M hM => hr ⟨M,hM⟩⟩

end LogRank.MatchingCover
