module
public import LogRank.PermutationNetwork.Local

/-!
# Fixed blocks of size between five and eight

Combine small blocks until their union has at least five points.
At most four points are left in a single small block, independent
of the requested permutation. Give this block its own layer so that
it can be enlarged to five points without any disjointness constraint.
-/

@[expose] public section
noncomputable section
namespace LogRank.PermutationNetwork
open Equiv Finset
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

variable {B : List (Finset X)} {L : List (List (Finset X))}

namespace Pack

theorem group (h : Good 2 8 B) :
    ∃ (E : Finset X) (C : List (Finset X)), Good 5 8 C ∧ E.card ≤ 4 ∧
      Disjoint E (area C) ∧ E ∪ area C ⊆ area B ∧
      ∀ σ, even B σ → even (E::C) σ := by
  induction B with
  | nil =>
    refine ⟨∅,[],Good.nil,by simp,by simp,by simp,fun σ hσ => ?_⟩
    rw [hσ.of_nil]
    exact Runs.single ⟨Perm.sign_one,by simp⟩
  | cons b B ih =>
    obtain ⟨E,C,hC,hE,hd,ha,hf⟩ := ih h.tail
    obtain ⟨h₁,h₂⟩ := disjoint_union_right.mp (h.separate.mono_right ha)
    by_cases hb : 5 ≤ b.card
    · refine ⟨E,b::C,Good.cons h₂ ⟨hb,h.head.2⟩ hC,hE,
        disjoint_union_right.mpr ⟨h₁.symm,hd⟩,?_,fun σ hσ => ?_⟩
      · rw [area_cons,area_cons,union_left_comm]
        exact union_subset_union Subset.rfl ha
      obtain ⟨u,v,hu,hv,rfl⟩ := hσ.split
      obtain ⟨w,z,hw,hz,rfl⟩ := (hf v hv).split
      rw [← mul_assoc,(commute hu.2 hw.2 h₁).eq,mul_assoc]
      exact Runs.cons hw (Runs.cons hu hz)
    have hd' : Disjoint (b ∪ E) (area C) := disjoint_union_left.mpr ⟨h₂,hd⟩
    have ha' : b ∪ E ∪ area C ⊆ area (b::B) := by
      rw [union_assoc]
      exact union_subset_union Subset.rfl ha
    have he (σ : Perm X) (hσ : even (b::B) σ) : even ((b ∪ E)::C) σ := by
      obtain ⟨u,v,hu,hv,rfl⟩ := hσ.split
      obtain ⟨w,z,hw,hz,rfl⟩ := (hf v hv).split
      rw [← mul_assoc]
      have hsign : (u*w).sign = 1 := by
        rw [Perm.sign_mul,show u.sign = 1 from hu.1,show w.sign = 1 from hw.1,mul_one]
      exact Runs.cons ⟨hsign,supported_mul hu.2 hw.2⟩ hz
    by_cases hs : (b ∪ E).card ≤ 4
    · exact ⟨b ∪ E,C,hC,hs,hd',ha',he⟩
    have hi := card_union_le b E
    refine ⟨∅,(b ∪ E)::C,Good.cons hd' (by omega) hC,by simp,by simp,
      by rwa [empty_union,area_cons],fun σ hσ => ?_⟩
    simpa only [one_mul] using
      (Runs.cons (show slot (fun w : Perm X => w.sign = 1) ∅ 1 from
        ⟨Perm.sign_one,by simp⟩) (he σ hσ))

lemma pad (hX : 5 ≤ Fintype.card X) (h : Good 2 8 B) :
    ∃ L : List (List (Finset X)), L.length = 2 ∧ (∀ b ∈ L, Good 5 8 b) ∧
      ∀ σ, even B σ → Runs layer L σ := by
  obtain ⟨E,C,hC,hE,_,_,hf⟩ := group h
  obtain ⟨D,hD,_,hd⟩ := exists_subsuperset_card_eq (subset_univ E)
    (show E.card ≤ 5 by omega) (by rwa [card_univ])
  refine ⟨[[D],C],rfl,fun b hb => ?_,fun σ hσ => ?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl
    · exact Good.cons (by simp) (by omega) Good.nil
    exact hC
  obtain ⟨u,v,hu,hv,rfl⟩ := (hf σ hσ).split
  have he : even [D] u := Runs.single ⟨hu.1,hu.2.trans hD⟩
  exact Runs.cons he (Runs.single hv)

lemma batch (hX : 5 ≤ Fintype.card X) (h : Good 2 4 B) :
    ∃ L : List (List (Finset X)), L.length = 4 ∧ (∀ b ∈ L, Good 5 8 b) ∧
      ∀ σ, Parity.balanced B σ → Runs layer L σ := by
  obtain ⟨C,D,hC,hD,_,_,hf⟩ := Parity.pair_up h
  obtain ⟨L,hL,hL',hl⟩ := pad hX hC
  obtain ⟨R,hR,hR',hr⟩ := pad hX hD
  refine ⟨L++R,by simp [hL,hR],fun b hb => ?_,fun σ hσ => ?_⟩
  · exact (List.mem_append.mp hb).elim (hL' b) (hR' b)
  obtain ⟨u,v,hu,hv,rfl⟩ := hf σ hσ
  exact (hl _ hu).append (hr _ hv)

theorem stages (hX : 5 ≤ Fintype.card X) (h : ∀ B ∈ L, Good 2 4 B) :
    ∃ R : List (List (Finset X)), R.length = 4 * L.length ∧ (∀ b ∈ R, Good 5 8 b) ∧
      ∀ σ, Runs Parity.balanced L σ → Runs layer R σ := by
  induction L with
  | nil =>
    refine ⟨[],rfl,by simp,fun σ hσ => ?_⟩
    rw [hσ.of_nil]
    exact Runs.nil
  | cons b L ih =>
    obtain ⟨D,hD,hD',hd⟩ := batch hX (h _ List.mem_cons_self)
    obtain ⟨R,hR,hR',hr⟩ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    refine ⟨D++R,by rw [List.length_append,List.length_cons,hD,hR]; omega,
      fun c hc => ?_,fun σ hσ => ?_⟩
    · exact (List.mem_append.mp hc).elim (hD' c) (hR' c)
    obtain ⟨u,v,hu,hv,rfl⟩ := hσ.split
    exact (hd _ hu).append (hr _ hv)

end Pack
end LogRank.PermutationNetwork
