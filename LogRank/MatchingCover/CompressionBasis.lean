module
public import LogRank.Matching.Spec
public import LogRank.Fractional.Linear

/-!
# Row and column bases for perfect matchings

The row basis covers each usable edge. The column basis supplies
edge predicates that distinguish every pair of perfect matchings.
-/

@[expose] public section
noncomputable section
namespace LogRank.MatchingCover.Compression
open Finset Fractional Matching
open scoped Classical

variable {V E : Type} [Fintype E] (G : Network V E)

abbrev PM := {M : Finset E // IsPerfect G M}

def incidence := Matrix.of fun M : PM G => vec M.val

def usable (e : E) := ∃ M : PM G, e ∈ M.val

def active (v : V) := (incident G v).filter (usable G)

def Determines (D : Finset E) :=
  ∀ M N : PM G, (∀ j ∈ D, j ∈ M.val ↔ j ∈ N.val) → M = N

lemma incidence_rank : (incidence G).rank = rank G := by
  have he : Set.range (incidence G).row = points G := by
    ext x
    constructor
    · rintro ⟨M,rfl⟩
      exact ⟨M.val,M.property,rfl⟩
    rintro ⟨M,hM,rfl⟩
    exact ⟨⟨M,hM⟩,rfl⟩
  rw [Matrix.rank_eq_finrank_span_row,he]
  rfl

lemma rows : ∃ B : Finset (PM G), B.card = rank G ∧
    ∀ e, usable G e → ∃ M ∈ B, e ∈ M.val := by
  obtain ⟨B,_,hc,hs⟩ := basis_exists (incidence G) univ univ
  rw [rankOn_univ,incidence_rank] at hc
  refine ⟨B,hc,?_⟩
  rintro e ⟨M,he⟩
  by_contra! h
  obtain ⟨w,hw⟩ := hs M (mem_univ _)
  have hz : ∑ m ∈ B, w m * incidence G m e = 0 :=
    sum_eq_zero fun m hm => by simp [incidence,vec,h m hm]
  have h' := (hw e (mem_univ _)).trans hz
  simp [incidence,vec,he] at h'

lemma columns : ∃ D : Finset E, D.card = rank G ∧ Determines G D := by
  obtain ⟨D,_,hc,hs⟩ := basis_exists (incidence G).transpose univ univ
  rw [rankOn_univ,Matrix.rank_transpose,incidence_rank] at hc
  refine ⟨D,hc,fun M N he => Subtype.ext (Finset.ext fun e => ?_)⟩
  obtain ⟨w,hw⟩ := hs e (mem_univ _)
  have h : vec M.val e = vec N.val e := by
    refine (hw M (mem_univ _)).trans (Eq.trans ?_ (hw N (mem_univ _)).symm)
    refine sum_congr rfl fun j hj => ?_
    simp [incidence,vec,he j hj]
  by_cases hM : e ∈ M.val <;> by_cases hN : e ∈ N.val <;> simp_all [vec]

lemma degree_of_cover {A : Type} (S : Finset A) (M : A → Finset E)
    (h : ∀ a ∈ S, IsPerfect G (M a)) (v : V) :
    ((S.biUnion M) ∩ incident G v).card ≤ S.card := by
  have hsub : S.biUnion M ∩ incident G v ⊆ S.biUnion (fun a => M a ∩ incident G v) := by
    intro e he
    obtain ⟨he,hv⟩ := mem_inter.mp he
    obtain ⟨a,ha,hm⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨a,ha,mem_inter.mpr ⟨hm,hv⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  simp_rw [sum_congr (s₂ := S) rfl (fun a ha => h a ha v)]
  simp

lemma degree (v : V) : (active G v).card ≤ rank G := by
  obtain ⟨B,hc,hb⟩ := rows G
  rw [← hc]
  refine (card_le_card ?_).trans (degree_of_cover G B Subtype.val (fun m _ => m.property) v)
  intro e he
  obtain ⟨hi,ha⟩ := mem_filter.mp he
  exact mem_inter.mpr ⟨mem_biUnion.mpr (hb e ha),hi⟩

end LogRank.MatchingCover.Compression
