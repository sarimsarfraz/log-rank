module
public import LogRank.MatchingTutte.Graph

/-! Each odd component sends at least one unit of weight to the deleted vertices. -/
@[expose] public section
noncomputable section
namespace LogRank.MatchingTutte
open Finset
open scoped Classical Pointwise

variable {V E : Type} {G : Matching.Network V E} {x : E → ℝ}


open Matching SimpleGraph
variable [Fintype V] [Fintype E] (h : Admissible G x) (U : Set V)

include h

lemma charge (D : Finset (rest (graph G x) U).ConnectedComponent) (e : E) :
    (∑ C ∈ D, if e ∈ cut G (block C) then x e else 0) ≤
      ∑ v ∈ U.toFinset, if e ∈ incident G v then x e else 0 := by
  have hn (v : V) (_ : v ∈ U.toFinset) :
      0 ≤ if e ∈ incident G v then x e else 0 := ite_nonneg (h.nonneg e) le_rfl
  rcases (h.nonneg e).eq_or_lt with he|he
  · simp [← he]
  by_cases ha : ∃ C ∈ D, e ∈ cut G (block C)
  · obtain ⟨C,hc,hc'⟩ := ha
    obtain ⟨u,_,v,hv,he'⟩ := boundary he hc'
    have hi : e ∈ incident G v := mem_filter.mpr ⟨mem_univ _,by rw [he'];simp⟩
    rw [sum_eq_single_of_mem C hc,ite_eq_left hc']
    · exact (ite_eq_left (e := (0:ℝ)) (t := x e) hi).symm.le.trans
        (single_le_sum hn (Set.mem_toFinset.mpr hv))
    intro C' _ hne
    exact ite_eq_right (fun hh => hne (boundary_unique he hh hc'))
  push Not at ha
  rw [sum_eq_zero fun C hc => ite_eq_right (ha C hc)]
  exact sum_nonneg hn

lemma odd_bound (D : Finset (rest (graph G x) U).ConnectedComponent)
    (hd : ∀ C ∈ D, C ∈ (rest (graph G x) U).oddComponents) : D.card ≤ U.toFinset.card := by
  have hc (C) (hc : C ∈ D) : 1 ≤ ∑ e ∈ cut G (block C), x e :=
    h.odd _ (block_odd (hd C hc))
  have ha := sum_le_sum (s := univ) fun e _ => charge h U D e
  rw [sum_comm,sum_comm (s := univ) (t := U.toFinset)] at ha
  simp only [sum_ite_mem,univ_inter] at ha
  have hb := (sum_le_sum hc).trans ha
  simp only [h.degree,sum_const,nsmul_eq_mul,mul_one] at hb
  exact_mod_cast hb

theorem support_graph : ∃ M : (graph G x).Subgraph, M.IsPerfectMatching := by
  apply tutte.mpr
  intro U
  have hi := odd_bound h U (rest (graph G x) U).oddComponents.toFinset
    (fun _ hc => Set.mem_toFinset.mp hc)
  rw [← Set.ncard_eq_toFinset_card',← Set.ncard_eq_toFinset_card'] at hi
  exact not_lt.mpr hi

end LogRank.MatchingTutte
