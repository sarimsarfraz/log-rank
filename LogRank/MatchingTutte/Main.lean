module
public import LogRank.MatchingTutte.Charge

/-! A supported perfect matching for a feasible multigraph point. -/
@[expose] public section
noncomputable section
namespace LogRank.MatchingTutte
open Finset
open scoped Classical Pointwise

variable {V E : Type} {G : Matching.Network V E} {x : E → ℝ}


open Matching SimpleGraph
variable [Fintype V] [Fintype E]

theorem lift {M : (graph G x).Subgraph} (hM : M.IsPerfectMatching) :
    ∃ A : Finset E, IsPerfect G A ∧ ∀ e ∈ A, 0 < x e := by
  -- Choose once per unordered vertex pair, including for parallel edges.
  let C := {S : Finset V // ∃ u v, M.Adj u v ∧ S = {u,v}}
  have choice (c : C) : ∃ e, 0 < x e ∧ G.ends e = c.val := by
    obtain ⟨u,v,h,hc⟩ := c.property
    rw [hc]
    exact (show (graph G x).Adj u v from h.adj_sub).2
  choose edge hp he using choice
  have oriented (c : C) (v : V) (hv : v ∈ c.val) :
      ∃ u, M.Adj v u ∧ c.val = {v,u} := by
    obtain ⟨a,b,hab,hc⟩ := c.property
    rw [hc] at hv
    rcases mem_insert.mp hv with rfl|h
    · exact ⟨b,hab,hc⟩
    obtain rfl := mem_singleton.mp h
    exact ⟨a,hab.symm,hc.trans (pair_comm _ _)⟩
  let A := univ.image edge
  refine ⟨A,?_,?_⟩
  · intro v
    obtain ⟨u,hu,_⟩ := hM.1 (hM.2 v)
    let c : C := ⟨{v,u},v,u,hu,rfl⟩
    refine card_eq_one.mpr ⟨edge c,eq_singleton_iff_unique_mem.mpr ⟨?_,?_⟩⟩
    · exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ c),
        mem_filter.mpr ⟨mem_univ _,by rw [he];exact mem_insert_self _ _⟩⟩
    intro e h
    obtain ⟨he',hv⟩ := mem_inter.mp h
    obtain ⟨d,_,rfl⟩ := mem_image.mp he'
    have hd := (mem_filter.mp hv).2
    rw [he d] at hd
    obtain ⟨w,hw,hd'⟩ := oriented d v hd
    have hw' := hM.1.eq_of_adj_left hw hu
    rw [hw'] at hd'
    exact congrArg edge (Subtype.ext hd')
  intro e he'
  obtain ⟨c,_,rfl⟩ := mem_image.mp he'
  exact hp c

end LogRank.MatchingTutte

namespace LogRank.Matching

/-- Feasibility of the degree and odd-cut inequalities implies existence of
a perfect matching of strictly positive edges, even with parallel edges. -/
theorem supported {V E : Type} [Fintype V] [Fintype E] {G : Network V E}
    {x : E → ℝ} (h : Admissible G x) :
    ∃ M : Finset E, IsPerfect G M ∧ ∀ e ∈ M, 0 < x e := by
  obtain ⟨_,hM⟩ := MatchingTutte.support_graph h
  exact MatchingTutte.lift hM

end LogRank.Matching
