module
public import LogRank.MatchingCubicBase.Four

/-! Base of the tight-cut recursion for cubic multigraphs. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E : Type}

/-- The cubic potential bound when there is no nontrivial tight odd cut.
The polytope theorem is an explicit input. -/
theorem cubic_base [Fintype V] [Fintype E] (G : Network V E)
    (hp : ∀ x, Admissible G x ↔ x ∈ convexHull ℝ (points G))
    (hc : Cubic G) (hv : 4 ≤ Fintype.card V)
    (hn : ∀ S : Finset V, Odd S.card → 1 < S.card → 1 < Sᶜ.card →
      ∃ M, IsPerfect G M ∧ (M ∩ cut G S).card ≠ 1) :
    Fintype.card V + 2 * (bad G).card + 42 ≤ 14 * rank G + 4 := by
  have hs := CubicBase.sizes hc
  have hr := CubicBase.rank_lower hp hc (by omega) hn
  have hd := (CubicBase.degrees G).range.finrank_le
  rw [finrank_pi] at hd
  have hb := card_le_univ (bad G)
  by_cases h4 : Fintype.card V = 4
  · by_cases h : (bad G).Nonempty
    · have := CubicBase.rank_lt hc h4 h
      omega
    have := not_nonempty_iff_eq_empty.mp h
    rw [this,card_empty]
    omega
  omega

end LogRank.Matching
