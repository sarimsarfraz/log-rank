module

public import LogRank.Lift.Parameters
public import LogRank.Lift.Rectangle

/-!
# The lifting step

Following a large monochromatic protocol rectangle gives one Walsh rank at
most `(r+1)/2`. Projecting the support to a quotient then leaves at most
`(r+1)/2 + r/8 ≤ 7r/8` classes whenever `r ≥ 2`.
-/

@[expose] public section

namespace LogRank
open Finset Lift
open scoped Classical

theorem lift_step : LiftStep := by
  refine ⟨stepConstant, stepConstant_ge_one, ?_⟩
  intro G instG instF hG f D hprot hr
  obtain ⟨X, hX, ht⟩ := small_side hG f hprot
  have hx : 0 < X.card := Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_le hX)
  let : Nonempty X := (card_pos.mp hx).to_subtype
  let a := (Subtype.val : support f → AddChar G ℂ)
  have hc : Fintype.card (support f) = sparsity f := Fintype.card_coe _
  have hp : 0 < Fintype.card (support f) := by rw [hc]; omega
  obtain ⟨B, hb, hq⟩ := dense_walsh_projection hG a X hX hp
  rw [hc] at hb hq
  refine ⟨B, hb, ?_⟩
  let q := QuotientAddGroup.mk' (AddSubgroup.closure (B : Set (AddChar G ℂ)))
  have hi : univ.image (fun i ↦ q (a i)) = (support f).image q := by
    ext t
    simp [a]
  change ((univ.image (fun i ↦ q (a i))).card : ℝ) ≤ _ at hq
  rw [hi] at hq
  have ht' : 2 * ((walsh a X).rank : ℝ) ≤ 1 + sparsity f := by exact_mod_cast ht
  have hr' : (2 : ℝ) ≤ sparsity f := by exact_mod_cast hr
  have hfinal : 8 * (((support f).image q).card : ℝ) ≤ 7 * (sparsity f : ℝ) := by
    linarith
  exact_mod_cast hfinal

end LogRank
