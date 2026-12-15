module
public import LogRank.Switching.Spec

/-!
# Every affine line in each example has constant first coordinate

A finite difference of the defining equation already forces the
first component of the direction to vanish.
-/
@[expose] public section
noncomputable section
namespace LogRank.Switching
open Finset
open scoped Classical

variable {X Y : Type}

theorem cylinders_line (a b : Axis → ℝ) (h : ∀ t : ℝ, Cylinders (a + t • b)) :
    b .p = 0 := by
  simp only [Cylinders,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
  have ht : b .p ^ 4 = 0 := by
    linear_combination (h 4 - 4 * h 3 + 6 * h 2 - 4 * h 1 + h 0) / 24
  exact (pow_eq_zero_iff (by decide : (4:ℕ) ≠ 0)).mp ht

theorem cubic_line (a b : Fin 4 → ℝ) (h : ∀ t : ℝ, Cubic (a + t • b)) :
    b 0 = 0 := by
  simp only [Cubic,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
  have ht : b 0 ^ 3 = 0 := by
    linear_combination (h 3 - 3 * h 2 + 3 * h 1 - h 0) / 6
  exact (pow_eq_zero_iff (by decide : (3:ℕ) ≠ 0)).mp ht

theorem quadrics_line (a b : Fin 5 → ℝ) (h : ∀ t : ℝ, Quadrics (a + t • b)) :
    b 0 = 0 ∧ b 1 = 0 := by
  simp only [Quadrics,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
  have hz : b 1 ^ 2 = 0 := by
    linear_combination (2 * (h 1).2 - (h 2).2 - (h 0).2) / 2
  have hz' := sq_eq_zero_iff.mp hz
  simp only [hz',mul_zero,add_zero] at h
  have hp : b 0 ^ 2 = 0 := by
    linear_combination ((h 2).1 - 2 * (h 1).1 + (h 0).1) / 2
  exact ⟨sq_eq_zero_iff.mp hp,hz'⟩

end LogRank.Switching
