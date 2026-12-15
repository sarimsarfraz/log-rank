module

public import LogRank.TwoThirds.AbelianTrees
public import LogRank.TwoThirds

/-!
# Parity and character bit bounds for signs and finite ranges
-/

@[expose] public section
noncomputable section
namespace LogRank
open Real Finset
open scoped Classical

theorem xor_two_thirds : XorTwoThirds :=
  TwoThirds.xor TwoThirds.inverse

theorem abelian_two_thirds : AbelianTwoThirds :=
  TwoThirds.abelian TwoThirds.inverse

theorem complex_range_two_thirds : ComplexRangeTwoThirds := by
  intro b G _ _ f hb
  let B := exp (10^17 * (((b:ℝ)+2) * log (2 * ((complexSparsity f:ℝ) + 1))) ^ (2/3:ℝ))
  have ht (v : ℂ) : CharacterTree (fun x => decide (f x = v)) ⌊B⌋₊ := by
    obtain ⟨k,hk,hcost,_⟩ := abelian_two_thirds G (Range.levelSet f v)
    exact hk.mono (Nat.le_floor (hcost.trans
      (TwoThirds.recode (Range.levelSet_bound f v b hb) (sparsity_pos _))))
  have hT := value_tree_of_levels f ht
  have hc : (((univ.image f).card * ⌊B⌋₊ : ℕ) : ℝ) ≤ twoThirdsValueCost b (complexSparsity f) := by
    rw [Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.mpr hb) (Nat.floor_le (exp_pos _).le) (by positivity)
      (Nat.cast_nonneg _)
  refine ⟨_,hT,hc,hT.protocol,?_⟩
  rw [complex_rank_identity,Nat.cast_mul 2,Nat.cast_two]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

theorem real_range_two_thirds : RealRangeTwoThirds := by
  intro b G _ _ f hb r
  have hc : (univ.image (fun x => (f x:ℂ))).card ≤ b := by
    rw [show (fun x => (f x:ℂ)) = Complex.ofReal ∘ f from rfl,← image_image]
    exact card_image_le.trans hb
  obtain ⟨k,hk,hc,_,_⟩ := complex_range_two_thirds b G _ hc
  have ht : ValueTree f k := hk.map Complex.re
  have hr : r = complexSparsity (fun x => (f x:ℂ)) := real_rank_identity f
  rw [← hr] at hc
  refine ⟨k,ht,hc,ht.protocol,?_⟩
  rw [Nat.cast_mul,Nat.cast_two]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

end LogRank
