module
public import LogRank.Matching.Glue

/-! The perfect matching polytope theorem for finite loopless multigraphs. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E X Y I : Type}

variable [Fintype E] {G : Network V E} {M R : Finset E} {S T : Finset V} {x y : E → ℝ}

variable [Fintype V]

open Contract

lemma Contract.smaller (hs : 1 < Sᶜ.card) :
    Fintype.card (Vertex S) < Fintype.card V := by
  rw [card_compl] at hs
  rw [vertex_card]
  omega

lemma Contract.force (hx : Admissible G x) (hs : Odd S.card)
    (hw : weight G x S = 1) (h : Every (net G S)) {e : E}
    (he : e ∈ cut G S) (he' : 0 < x e) :
    ∃ N : Finset (Edge G S), Good (net G S) (res G S x) N ∧ boundary N = {e} := by
  let a : Edge G S := ⟨e,touch_cut he⟩
  obtain ⟨N,hN,hA⟩ := h.forced (Contract.admissible hx hs hw)
    (show 0 < res G S x a from he')
  obtain ⟨b,hb,_⟩ := single hN.perfect
  have hmem : e ∈ boundary N := mem_inter.mpr ⟨val_flat.mpr hA,he⟩
  rw [hb,mem_singleton] at hmem
  exact ⟨N,hN,by rwa [hmem]⟩

omit [Fintype V] in
lemma exists_crossing (hx : Admissible G x) (hw : weight G x S = 1) :
    ∃ e ∈ cut G S, 0 < x e := by
  by_contra! h
  have h0 : weight G x S = 0 := sum_eq_zero fun e he => (h e he).antisymm (hx.nonneg e)
  exact zero_ne_one (h0.symm.trans hw)

theorem every {V E : Type} [Fintype V] [Fintype E] (G : Network V E) : Every G := by
  intro x hx
  by_cases h : ∃ S : Finset V, Odd S.card ∧ 1 < S.card ∧ 1 < Sᶜ.card ∧ weight G x S = 1
  · obtain ⟨S,hs,h₁,h₂,hw⟩ := h
    obtain ⟨e,he,he'⟩ := exists_crossing hx hw
    have hn := every (net G S)
    have hp := every (net G Sᶜ)
    obtain ⟨N,hN,hb⟩ := force hx hs hw hn he he'
    obtain ⟨P,hP,hb'⟩ := force hx (odd_compl hx.even hs)
      (by rw [weight_compl,hw]) hp (by rwa [cut_compl]) he'
    exact good_glue hx hs hw rfl (hb.trans hb'.symm) hN hP
  exact unsplit hx h
termination_by Fintype.card V
decreasing_by
  · exact smaller h₂
  · exact smaller (S := Sᶜ) (by rwa [compl_compl])

/-- A nonnegative vector with degree one at each vertex lies in the perfect matching
polytope exactly when every odd set has boundary weight at least one. -/
theorem polytope (G : Network V E) (x : E → ℝ) :
    Admissible G x ↔ x ∈ convexHull ℝ (points G) :=
  (every G).hull x

end LogRank.Matching
