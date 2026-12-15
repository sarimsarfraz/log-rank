module
public import LogRank.SimpleDegree.Exceptional.Fixed
public import LogRank.SimpleDegree.Exceptional.Albert

/-! Central images of the twisted cubic stabilizer. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F]

open Real

variable [Finite F] {S ι : Type} [Group S] [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem twisted_e6_central_criteria (σ : F →+* F) (hσ : Function.Involutive σ)
    (p : twistedE6 σ →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center (twistedE6 σ)) :
    ManySeparated S ∧ FewDifferences S :=
  linear_criteria (slToTwistedE6 σ) (slToTwistedE6_injective σ)
    (fixed_size σ hσ) albert_dim (by decide) p hp hk

theorem twisted_e6_criteria (σ : F →+* F) (hσ : Function.Involutive σ) :
    ManySeparated (twistedE6 σ) ∧ FewDifferences (twistedE6 σ) :=
  twisted_e6_central_criteria σ hσ (MonoidHom.id _) Function.surjective_id (by simp)

theorem twisted_e6_cover (σ : F →+* F) (hσ : Function.Involutive σ)
    (p : twistedE6 σ →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center (twistedE6 σ))
    (ρ : S →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card S:ℝ) ≤ 2916 * log (2*(Fintype.card ι:ℝ))^2 := by
  have h := linear_order (slToTwistedE6 σ) (slToTwistedE6_injective σ)
    (fixed_size σ hσ) albert_dim p hp hk ρ hi hu
  norm_num at h
  exact h

theorem twisted_e6_order (σ : F →+* F) (hσ : Function.Involutive σ)
    (ρ : twistedE6 σ →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card (twistedE6 σ):ℝ) ≤ 2916 * log (2*(Fintype.card ι:ℝ))^2 :=
  twisted_e6_cover σ hσ (MonoidHom.id _) Function.surjective_id (by simp) ρ hi hu

end LogRank.Exceptional
