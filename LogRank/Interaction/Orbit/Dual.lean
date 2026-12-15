module
public import LogRank.Interaction.Orbit.Action
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! The contragredient action on complex-valued additive characters. -/

@[expose] public section
noncomputable section
namespace LogRank.Interaction

variable {Q V : Type} [Group Q] [AddCommGroup V] (ρ : Q →* AddMonoid.End V)

def dualAction : Q →* AddMonoid.End (AddChar V ℂ) where
  toFun g := {
    toFun := fun χ => χ.compAddMonoidHom (ρ g⁻¹)
    map_zero' := rfl
    map_add' := fun _ _ => rfl
  }
  map_one' := by
    ext χ x
    change χ (ρ (1:Q)⁻¹ x) = χ x
    rw [inv_one,act_one]
  map_mul' g h := by
    ext χ x
    change χ (ρ (g*h)⁻¹ x) = χ (ρ h⁻¹ (ρ g⁻¹ x))
    rw [mul_inv_rev,act_mul]

@[simp] theorem dualAction_apply (g : Q) (χ : AddChar V ℂ) (x : V) :
    dualAction ρ g χ x = χ (ρ g⁻¹ x) := rfl

theorem dualAction_cancel (g : Q) (χ : AddChar V ℂ) (x : V) :
    dualAction ρ g χ (ρ g x) = χ x := by rw [dualAction_apply,act_inv]

end LogRank.Interaction
