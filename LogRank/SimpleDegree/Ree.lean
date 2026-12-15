module
public import LogRank.SimpleDegree.ReeModel
public import LogRank.SimpleDegree.Dilation

/-! All nonzero dilations on the center of the upper unipotent group in the small Ree model. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical Matrix ComplexConjugate

variable {F S ι : Type} [Field F] [Group S] [Fintype ι] [DecidableEq ι]


open Matrix Twisted

namespace Ree

variable (θ : F →+* F)

lemma root_add [CharP F 3] (x y : F) : gamma θ (x + y) = gamma θ x * gamma θ y := by
  apply GeneralLinearGroup.ext
  intro i j
  simp only [GeneralLinearGroup.coe_mul, gamma, upper, GeneralLinearGroup.val_mkOfDetNeZero,
    Matrix.mul_apply, Fin.sum_univ_seven]
  have h : (3:F) = 0 := by simpa using CharP.cast_eq_zero F 3
  fin_cases i <;> fin_cases j <;> simp
  all_goals first | ring1 | linear_combination -(θ x * θ y) * h

lemma root_injective : Function.Injective (gamma θ) := by
  intro x y h
  exact congrArg (fun A : GeneralLinearGroup (Fin 7) F => A.val 1 6) h

lemma factor_injective : Function.Injective (fun c : Fˣ => (c:F)⁻¹) :=
  fun _ _ h => Units.ext (inv_injective h)

lemma move (c : Fˣ) (x : F) :
    gamma θ x * diagonalGenerator θ c =
    diagonalGenerator θ c * gamma θ ((c:F)⁻¹ * x) := by
  have ht := (map_ne_zero θ).mpr c.ne_zero
  apply GeneralLinearGroup.ext
  intro i j
  simp only [GeneralLinearGroup.coe_mul, gamma, upper, diagonalGenerator, torus,
    GeneralLinearGroup.val_mkOfDetNeZero, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [diagonalEntries] <;> field_simp

end Ree

variable [CharP F 3] [Finite F] [Nonempty ι]

/-- This includes every field of the standard order 3^(2m+1).
The additive subgroup and diagonal action work over any finite
extension of the prime field with the chosen Frobenius power. -/
theorem small_ree_cover (m : ℕ)
    (p : smallReeGroup F m →* S) (hp : Function.Surjective p)
    (hk : p.ker ≤ center (smallReeGroup F m))
    (ρ : S →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card S:ℝ) ≤ 98 * log (2*(Fintype.card ι:ℝ))^2 := by
  let θ := iterateFrobenius F 3 m
  have h := matrix_dilation (smallReeGroup F m) (Ree.gamma θ)
    (Ree.gamma_mem θ) (Ree.root_add θ) (Ree.root_injective θ)
    (fun c : Fˣ => (c:F)⁻¹) Ree.factor_injective
    (Ree.diagonalGenerator θ) (Ree.diagonal_mem θ) (Ree.move θ) p hp hk ρ hi hu
  norm_num at h
  exact h

theorem small_ree_order (m : ℕ)
    (ρ : smallReeGroup F m →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card (smallReeGroup F m):ℝ) ≤ 98 * log (2*(Fintype.card ι:ℝ))^2 := by
  exact small_ree_cover m (MonoidHom.id _) Function.surjective_id (by simp) ρ hi hu

end LogRank.SimpleDegree
