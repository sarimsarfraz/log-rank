module
public import LogRank.SimpleDegree.Exceptional.Eight.Dilation
public import LogRank.SimpleDegree.Exceptional.Transfer

/-! Dilation certificates for the adjoint E₈ matrix group and its central quotients. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F] [Finite F] {S ι : Type} [Group S] [Fintype ι] [DecidableEq ι] [Nonempty ι]


open Eight SimpleDegree Real

theorem e8_size : Nat.card (splitE8 F) ≤ Nat.card F ^ 61504 := by
  have h := linear_size (splitE8 F)
  rw [Module.finrank_fintype_fun_eq_card,dimension,show (248:ℕ)^2 = 61504 by decide] at h
  exact h

theorem e8_central_criteria
    (p : splitE8 F →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center (splitE8 F)) :
    ManySeparated S ∧ FewDifferences S := by
  let _ := linear_finite (splitE8 F)
  let _ := Finite.of_surjective _ hp
  have hs := (Nat.card_le_card_of_surjective p hp).trans e8_size
  have hz : p (rootElement 1) ≠ 1 :=
    fun h => root_not_central (hk (MonoidHom.mem_ker.mpr h))
  exact ⟨dilation_separation rootElement root_add Units.val Units.val_injective
    diagonal root_move p hz (by rw [Nat.card_units];omega) hs (by decide),
    dilation_differences rootElement root_add Units.val Units.val_injective
    diagonal root_move p hz hs (by decide)⟩

theorem e8_criteria :
    ManySeparated (splitE8 F) ∧ FewDifferences (splitE8 F) :=
  e8_central_criteria (MonoidHom.id _) Function.surjective_id (by simp)

theorem e8_cover
    (p : splitE8 F →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center (splitE8 F))
    (ρ : S →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card S:ℝ) ≤ 123008 * log (2*(Fintype.card ι:ℝ))^2 := by
  let _ := linear_finite (splitE8 F)
  have h := dilation_order rootElement root_add root_injective Units.val Units.val_injective
    diagonal root_move e8_size p hp hk ρ hi hu
  norm_num at h
  exact h

theorem e8_order
    (ρ : splitE8 F →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card (splitE8 F):ℝ) ≤ 123008 * log (2*(Fintype.card ι:ℝ))^2 :=
  e8_cover (MonoidHom.id _) Function.surjective_id (by simp) ρ hi hu

end LogRank.Exceptional
