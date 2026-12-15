module
public import LogRank.MatchingCover.CompressionBasis

/-!
# Counting vertices of usable degree at least three

Any such vertex sees three different incident edges on some triple
of basis matchings. Applying the triple bound to the entire list of
ordered triples gives a count independent of the size of the graph.
-/

@[expose] public section
noncomputable section
namespace LogRank.MatchingCover.Compression
open Finset Matching
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)

def high := univ.filter fun v => 3 ≤ (active G v).card

def near := (high G).biUnion (active G)

private def triple {B : Finset (PM G)} (t : Fin 3 → B) (i : Fin 3) : Finset E :=
  (t i).val.val

private lemma rainbow_witness {B : Finset (PM G)}
    (hb : ∀ e, usable G e → ∃ M ∈ B, e ∈ M.val)
    (v : V) (hv : v ∈ high G) : ∃ t : Fin 3 → B, v ∈ rainbow G (triple G t) := by
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (mem_filter.mp hv).2
  choose m hm he using fun e : S => hb e.val (mem_filter.mp (hs e.property)).2
  let j : S ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa)
  let t : Fin 3 → B := fun i => ⟨m (j.symm i),hm (j.symm i)⟩
  refine ⟨t,mem_filter.mpr ⟨mem_univ _,le_antisymm ?_ ?_⟩⟩
  · simpa using degree_of_cover G univ (triple G t) (fun i _ => (t i).val.property) v
  refine hc.symm.le.trans ?_
  refine card_le_card fun e he' => mem_inter.mpr ⟨?_,(mem_filter.mp (hs he')).1⟩
  let a : S := ⟨e,he'⟩
  refine mem_biUnion.mpr ⟨j a,mem_univ _,?_⟩
  change e ∈ (m (j.symm (j a))).val
  rw [j.symm_apply_apply]
  exact he a

theorem card_high (h : TripleBound) : (high G).card ≤ 20*(rank G)^4 := by
  obtain ⟨B,hc,hb⟩ := rows G
  let S : Finset (Fin 3 → B) := univ
  have hsub : high G ⊆ S.biUnion (fun t => rainbow G (triple G t)) := by
    intro v hv
    obtain ⟨t,ht⟩ := rainbow_witness G hb v hv
    exact mem_biUnion.mpr ⟨t,mem_univ _,ht⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine le_trans (sum_le_sum (s := S) (fun t _ =>
    h G (triple G t) (fun i => (t i).val.property))) ?_
  simp only [sum_const,smul_eq_mul,S,card_univ,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_coe,hc]
  exact le_of_eq (by ring)

theorem card_near (h : TripleBound) : (near G).card ≤ 20*(rank G)^5 := by
  refine card_biUnion_le.trans ?_
  refine le_trans (sum_le_sum (s := high G) (fun v _ => degree G v)) ?_
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (card_high G h)).trans_eq (by ring)

end LogRank.MatchingCover.Compression
