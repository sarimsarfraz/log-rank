module
public import LogRank.SimpleDegree.Exceptional.Octonions
public import LogRank.SimpleDegree.Exceptional.Transfer

/-! Every central image of the degree-eight octonion group. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F]


lemma oct_dim : Module.finrank F (Oct F) = 8 := by
  simp [Oct, Module.finrank_prod]

open Real

variable [Finite F] {S ι : Type} [Group S] [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem g2_central_criteria
    (p : splitG2 F →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center (splitG2 F)) :
    ManySeparated S ∧ FewDifferences S :=
  linear_criteria slToG2 slToG2_injective (m := 1) (by simp)
    oct_dim (by decide) p hp hk

theorem g2_criteria :
    ManySeparated (splitG2 F) ∧ FewDifferences (splitG2 F) :=
  g2_central_criteria (MonoidHom.id _) Function.surjective_id (by simp)

theorem g2_cover
    (p : splitG2 F →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center (splitG2 F))
    (ρ : S →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card S:ℝ) ≤ 128 * log (2*(Fintype.card ι:ℝ))^2 := by
  have h := linear_order slToG2 slToG2_injective (m := 1) (by simp) oct_dim p hp hk ρ hi hu
  norm_num at h
  exact h

theorem g2_order
    (ρ : splitG2 F →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card (splitG2 F):ℝ) ≤ 128 * log (2*(Fintype.card ι:ℝ))^2 :=
  g2_cover (MonoidHom.id _) Function.surjective_id (by simp) ρ hi hu

end LogRank.Exceptional
