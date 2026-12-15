module

public import LogRank.Fusion.Assemble
public import LogRank.Fusion.Replace

/-! Finite fusion of two sum-preserving certificates.

Two independent witnesses are recombined along disjoint visible coordinates.
A four-cycle bound pays for retaining the event on the new visible input.
The list bound is applied to the full pair of output tuples after the swap.
Every first entry in a list determines its second entry by sum preservation,
so we can retain a single heavy swap atom on a positive mass of visible inputs.
This gives deterministic certificates for both new outputs. -/

@[expose] public section
noncomputable section
open scoped Classical

namespace LogRank

open Fusion Parent

/-- The mass threshold for the new event is uniform over all finite groups
and all witnesses. The list size enters only the new density cap. -/
theorem fusion_theorem : FusionTheorem := by
  intro C c hC hc _
  have hC₀ := lt_of_lt_of_le zero_lt_one hC
  let β := c ^ 4 / C ^ 2 / 4
  let ε := β / (C ^ 2 * 10)
  have hβ : 0 < β := by unfold β; positivity
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε, hε, ?_⟩
  intro R hR
  let t := β / R
  have ht : 0 < t := by unfold t; positivity
  let D := max 1 (max (C ^ 2 * 6 / t) (1 / β))
  have hD₁ : 1 ≤ D := le_max_left _ _
  have hD₂ : C ^ 2 * 6 ≤ t * D :=
    (div_le_iff₀' ht).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hD₃ : 1 ≤ D * β :=
    (div_le_iff₀ hβ).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hbudget : C ^ 2 * (10 * ε) + R * t + 2 * β ≤ c ^ 4 / C ^ 2 := by
    rw [← mul_assoc, show C ^ 2 * 10 * ε = β from mul_div_cancel₀ _ (by positivity),
      show (R : ℝ) * t = β from mul_div_cancel₀ _ (by positivity)]
    unfold β
    linarith
  refine ⟨β, D, hβ, hD₁, ?_⟩
  intro A I _ _ _ _ p σ W m n E g h J K hp hw hl hE hg hh hug huh hd
  obtain ⟨B, hs, hb, hm⟩ := prepare hp hC₀ hc hE hg hh hug huh hd
  exact B.finish hp hw hs hb (sq_nonneg C)
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    hl hβ ht (hbudget.trans hm) hD₂ (zero_le_one.trans hD₁) hD₃

end LogRank
