module
public import LogRank.Matching.Spec
public import Mathlib.Combinatorics.SimpleGraph.Tutte

/-! The positive support, deletion components and their boundaries in the original multigraph. -/
@[expose] public section
noncomputable section
namespace LogRank.MatchingTutte
open Finset
open scoped Classical Pointwise

variable {V E : Type} {G : Matching.Network V E} {x : E → ℝ}


open Matching SimpleGraph

def graph (G : Network V E) (x : E → ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e, 0 < x e ∧ G.ends e = {u,v}
  symm := ⟨by
    rintro u v ⟨hne,e,he,h⟩
    exact ⟨hne.symm,e,he,h.trans (pair_comm _ _)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [Fintype E]

lemma cut_pair {S : Finset V} {e : E} (h : e ∈ cut G S) :
    ∃ u ∈ S, ∃ v ∉ S, G.ends e = {u,v} := by
  have hc := (mem_filter.mp h).2
  have hd := card_inter_add_card_sdiff (G.ends e) S
  rw [hc,G.two] at hd
  obtain ⟨u,hu⟩ := card_eq_one.mp hc
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (G.ends e \ S).card = 1 by omega)
  have h₁ := mem_inter.mp (show u ∈ G.ends e ∩ S from hu.symm ▸ mem_singleton_self _)
  have h₂ := mem_sdiff.mp (show v ∈ G.ends e \ S from hv.symm ▸ mem_singleton_self _)
  have hne : u ≠ v := fun h => h₂.2 (h ▸ h₁.2)
  refine ⟨u,h₁.2,v,h₂.2,(eq_of_subset_of_card_le ?_ ?_).symm⟩
  · exact insert_subset h₁.1 (singleton_subset_iff.mpr h₂.1)
  simp [G.two,hne]

abbrev rest (H : SimpleGraph V) (U : Set V) := ((⊤ : H.Subgraph).deleteVerts U).coe

variable [Fintype V] {H : SimpleGraph V} {U : Set V}

def block (C : (rest H U).ConnectedComponent) : Finset V :=
  (Subtype.val '' C.supp).toFinset

lemma block_odd {C : (rest H U).ConnectedComponent}
    (hc : C ∈ (rest H U).oddComponents) : Odd (block C).card := by
  rw [block,← Set.ncard_eq_toFinset_card',Set.ncard_image_of_injective _ Subtype.val_injective]
  exact hc

lemma outside {C : (rest H U).ConnectedComponent} {v : V}
    (hv : v ∈ block C) : v ∉ U := by
  obtain ⟨w,_,rfl⟩ := Set.mem_toFinset.mp hv
  exact w.property.2

lemma block_unique {C D : (rest H U).ConnectedComponent} {v : V}
    (hc : v ∈ block C) (hd : v ∈ block D) : C = D := by
  obtain ⟨u,hu,rfl⟩ := Set.mem_toFinset.mp hc
  obtain ⟨w,hw,he⟩ := Set.mem_toFinset.mp hd
  rw [Subtype.ext he] at hw
  exact ConnectedComponent.eq_of_common_vertex hu hw

lemma frontier {C : (rest H U).ConnectedComponent} {u v : V}
    (hu : u ∈ block C) (hv : v ∉ block C) (hadj : H.Adj u v) : v ∈ U := by
  by_contra hh
  obtain ⟨w,hw,rfl⟩ := Set.mem_toFinset.mp hu
  let z : ((⊤ : H.Subgraph).deleteVerts U).verts := ⟨v,Set.mem_univ _,hh⟩
  have h : (rest H U).Adj w z := Subgraph.deleteVerts_adj.mpr
    ⟨w.property.1,w.property.2,z.property.1,z.property.2,Subgraph.top_adj.mpr hadj⟩
  exact hv (Set.mem_toFinset.mpr ⟨z,(C.mem_supp_congr_adj h).mp hw,rfl⟩)

lemma boundary {C : (rest (graph G x) U).ConnectedComponent} {e : E}
    (he : 0 < x e) (h : e ∈ cut G (block C)) :
    ∃ u ∈ block C, ∃ v ∈ U, G.ends e = {u,v} := by
  obtain ⟨u,hu,v,hv,he'⟩ := cut_pair h
  have hne : u ≠ v := fun h => hv (h ▸ hu)
  exact ⟨u,hu,v,frontier hu hv ⟨hne,e,he,he'⟩,he'⟩

lemma boundary_unique {C D : (rest (graph G x) U).ConnectedComponent} {e : E}
    (he : 0 < x e) (h : e ∈ cut G (block C)) (h' : e ∈ cut G (block D)) : C = D := by
  obtain ⟨u,hu,v,hv,he'⟩ := boundary he h
  obtain ⟨a,ha,b,_,he''⟩ := boundary he h'
  have hm : a ∈ ({u,v} : Finset V) := by rw [← he',he'']; simp
  have hau := (mem_insert.mp hm).resolve_right fun hg =>
    outside ha ((mem_singleton.mp hg).symm ▸ hv)
  exact block_unique hu (hau ▸ ha)

end LogRank.MatchingTutte
