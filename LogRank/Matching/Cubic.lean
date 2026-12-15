module
public import LogRank.Matching.Defect
public import LogRank.Matching.CutRank
public import LogRank.MatchingCubicBase

/-! A direct linear bound for the number of vertices in a colored cubic multigraph. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E X Y I : Type}


open Contract

theorem potential {V E : Type} [Fintype V] [Fintype E] (G : Network V E)
    (hc : Cubic G) (hv : 4 ≤ Fintype.card V) :
    Fintype.card V + 2 * (bad G).card + 42 ≤ 14 * rank G + 4 := by
  by_cases h : ∃ S : Finset V, Odd S.card ∧ 1 < S.card ∧ 1 < Sᶜ.card ∧ Tight G S
  · obtain ⟨S,hs,h₁,h₂,ht⟩ := h
    have ho := Nat.odd_iff.mp hs
    have hov := Nat.odd_iff.mp (odd_compl ((hc.2.choose_spec.1 0).admissible.even) hs)
    have h₃ : 4 ≤ Fintype.card (Vertex S) := by rw [vertex_card]; omega
    have h₄ : 4 ≤ Fintype.card (Vertex Sᶜ) := by rw [vertex_card]; omega
    have hL := potential (net G S) (cubic hc ht) h₃
    have hR := potential (net G Sᶜ) (cubic hc ht.compl) h₄
    have hb := bad_split hc ht
    have hr := cut_rank hc ht
    have hn : Fintype.card (Vertex S) + Fintype.card (Vertex Sᶜ) = Fintype.card V + 2 := by
      rw [vertex_card,vertex_card,card_compl]
      have := card_le_univ S
      omega
    omega
  apply cubic_base G (polytope G) hc hv
  intro S hs h₁ h₂
  by_contra! hg
  exact h ⟨S,hs,h₁,h₂,hg⟩
termination_by Fintype.card V
decreasing_by
  · exact smaller h₂
  · exact smaller (S := Sᶜ) (by rwa [compl_compl])

theorem vertices [Fintype V] [Fintype E] {G : Network V E} (hc : Cubic G) :
    Fintype.card V ≤ 14 * rank G := by
  by_cases hv : 4 ≤ Fintype.card V
  · have := potential G hc hv
    omega
  by_cases hp : 0 < Fintype.card V
  · have hn (S : Finset V) (_ : Odd S.card) (h₁ : 1 < S.card) (h₂ : 1 < Sᶜ.card) :
        ∃ M, IsPerfect G M ∧ (M ∩ cut G S).card ≠ 1 := by
      rw [card_compl] at h₂
      omega
    have hs := CubicBase.sizes hc
    have hr := CubicBase.rank_lower (polytope G) hc hp hn
    have hd := (CubicBase.degrees G).range.finrank_le
    rw [finrank_pi] at hd
    omega
  omega

theorem cubic_bound : CubicBound := by
  intro V E _ _ G hc
  have := vertices hc
  omega

end LogRank.Matching
