module
public import LogRank.SimpleDegree.SymplecticBlocks

/-! Quadratic order bounds for symplectic groups and all their central quotients. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical Matrix ComplexConjugate

variable {n F ι : Type} [Fintype n] [DecidableEq n] [Field F] [Fintype ι] [DecidableEq ι]


open Matrix

variable [Finite F] [Nonempty ι] {S : Type} [Group S]

theorem sp_cover (p : symplecticGroup n F →* S)
    (hp : Function.Surjective p) (hk : p.ker ≤ center (symplecticGroup n F))
    (ρ : S →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card S:ℝ) ≤ 72 * log (2*(Fintype.card ι:ℝ))^2 := by
  have hs := matrix_size (fun x : symplecticGroup n F => x.val) Subtype.val_injective
  rw [Fintype.card_sum, ← two_mul] at hs
  rw [show (72:ℝ) = 18 * (↑(2:ℕ) : ℝ)^2 by norm_num]
  by_cases hn : 2 ≤ Fintype.card n
  · exact cover_bound hn _ (slToSp_injective n F) p hp hk hs le_rfl ρ hi hu
  by_cases h : 0 < Fintype.card n
  · have := Fintype.card_pos_iff.mp h
    exact cover_bound (by simp) _ (slTwoToSp_injective n F) p hp hk hs
      (by rw [Fintype.card_fin]; omega) ρ hi hu
  let _ := Finite.of_surjective p hp
  have h₁ : Nat.card S ≤ 1 := by
    refine (Nat.card_le_card_of_surjective _ hp).trans (hs.trans ?_)
    simp [Nat.eq_zero_of_not_pos h]
  rw [le_antisymm h₁ Nat.card_pos,Nat.cast_one,log_one]
  positivity

theorem sp_order (ρ : symplecticGroup n F →* Matrix ι ι ℂ)
    (hi : Function.Injective ρ) (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card (symplecticGroup n F):ℝ) ≤
      72 * log (2*(Fintype.card ι:ℝ))^2 := by
  exact sp_cover (MonoidHom.id _) Function.surjective_id (by simp) ρ hi hu

theorem psp_order
    (ρ : (symplecticGroup n F ⧸ center (symplecticGroup n F)) →* Matrix ι ι ℂ)
    (hi : Function.Injective ρ) (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card (symplecticGroup n F ⧸ center (symplecticGroup n F)):ℝ) ≤
      72 * log (2*(Fintype.card ι:ℝ))^2 := by
  exact sp_cover (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
    (by rw [QuotientGroup.ker_mk']) ρ hi hu

end LogRank.SimpleDegree
