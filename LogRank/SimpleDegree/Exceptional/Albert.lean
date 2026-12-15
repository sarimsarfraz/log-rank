module
public import LogRank.SimpleDegree.Exceptional.AlbertAction
public import LogRank.SimpleDegree.Exceptional.Cubic
public import LogRank.SimpleDegree.Exceptional.G2

/-! Central images of the split cubic stabilizer and its unit stabilizer. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F]


lemma albert_dim : Module.finrank F (Albert F) = 27 := by
  simp [Albert,Oct,Module.finrank_prod]

open Real

variable [Finite F] {S ι : Type} [Group S] [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem f4_central_criteria
    (p : splitF4 F →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center (splitF4 F)) :
    ManySeparated S ∧ FewDifferences S :=
  linear_criteria slToF4 slToF4_injective (m := 1) (by simp)
    albert_dim (by decide) p hp hk

theorem f4_criteria :
    ManySeparated (splitF4 F) ∧ FewDifferences (splitF4 F) :=
  f4_central_criteria (MonoidHom.id _) Function.surjective_id (by simp)

theorem f4_cover
    (p : splitF4 F →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center (splitF4 F))
    (ρ : S →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card S:ℝ) ≤ 1458 * log (2*(Fintype.card ι:ℝ))^2 := by
  have h := linear_order slToF4 slToF4_injective (m := 1) (by simp) albert_dim p hp hk ρ hi hu
  norm_num at h
  exact h

theorem f4_order
    (ρ : splitF4 F →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card (splitF4 F):ℝ) ≤ 1458 * log (2*(Fintype.card ι:ℝ))^2 :=
  f4_cover (MonoidHom.id _) Function.surjective_id (by simp) ρ hi hu

theorem e6_central_criteria
    (p : splitE6 F →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center (splitE6 F)) :
    ManySeparated S ∧ FewDifferences S :=
  linear_criteria slToE6 slToE6_injective (m := 1) (by simp)
    albert_dim (by decide) p hp hk

theorem e6_criteria :
    ManySeparated (splitE6 F) ∧ FewDifferences (splitE6 F) :=
  e6_central_criteria (MonoidHom.id _) Function.surjective_id (by simp)

theorem e6_cover
    (p : splitE6 F →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center (splitE6 F))
    (ρ : S →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card S:ℝ) ≤ 1458 * log (2*(Fintype.card ι:ℝ))^2 := by
  have h := linear_order slToE6 slToE6_injective (m := 1) (by simp) albert_dim p hp hk ρ hi hu
  norm_num at h
  exact h

theorem e6_order
    (ρ : splitE6 F →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card (splitE6 F):ℝ) ≤ 1458 * log (2*(Fintype.card ι:ℝ))^2 :=
  e6_cover (MonoidHom.id _) Function.surjective_id (by simp) ρ hi hu

end LogRank.Exceptional
