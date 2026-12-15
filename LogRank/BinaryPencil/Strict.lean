module
public import LogRank.BinaryPencil.Average

/-! Strict maximum-rank bound by counting the zero map. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise

variable {K X Y : Type} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]


open Module Submodule

/-- Counting the zero map saves the last unit in twice the rank budget. -/
theorem strict_compression {I : Type} [Fintype I] [AddGroup I] (L : I →+ (X →ₗ[K] Y))
    {s : ℕ} (hs : 0 < s) (h : ∀ i, finrank K (L i).range ≤ s) :
    ∃ (W : Submodule K X) (Z : Submodule K Y),
      (∀ i, W.map (L i) ≤ Z) ∧ finrank K (X ⧸ W) + finrank K Z < 2*s := by
  obtain ⟨W,Z,hw,hc⟩ := average_compression L
  refine ⟨W,Z,hw, Nat.lt_of_mul_lt_mul_left (a := Fintype.card I) ?_⟩
  have h₀ : finrank K (L 0).range < s := by
    rw [map_zero, LinearMap.range_zero, finrank_bot]
    exact hs
  have he := sum_lt_sum (s := univ) (fun i _ => h i) ⟨0,mem_univ _,h₀⟩
  rw [sum_const,card_univ,smul_eq_mul] at he
  exact hc.trans_lt ((Nat.mul_lt_mul_of_pos_left he (by decide : 0 < 2)).trans_eq
    (mul_left_comm _ _ _))

end LogRank.BinaryPencil
