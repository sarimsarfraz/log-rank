module
public import LogRank.SimpleDegree.SuzukiModel
public import LogRank.SimpleDegree.Dilation
public import Mathlib.FieldTheory.Finite.Basic

/-! The full torus acts freely on the nonzero parameters of a Suzuki root group. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical Matrix ComplexConjugate

variable {F S ι : Type} [Field F] [Group S] [Fintype ι] [DecidableEq ι]


open Matrix Twisted

namespace Suzuki

variable (θ : F →+* F)

lemma root_add (x y : F) : U θ 0 (x + y) = U θ 0 x * U θ 0 y := by
  apply GeneralLinearGroup.ext
  intro i j
  simp only [GeneralLinearGroup.coe_mul, U, lower, GeneralLinearGroup.val_mkOfDetNeZero,
    Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp

lemma root_injective : Function.Injective (U θ 0) := by
  intro x y h
  exact congrArg (fun A : GeneralLinearGroup (Fin 4) F => A.val 3 1) h

def factor (c : Fˣ) : F := (c:F)^2 * θ c

lemma factor_injective (hθ : ∀ x, θ (θ x) = x^2) :
    Function.Injective (factor θ) := by
  have recover (c : Fˣ) : θ (factor θ c) / factor θ c = θ c := by
    have ht := (map_ne_zero θ).mpr c.ne_zero
    rw [factor,map_mul,map_pow,hθ]
    field_simp
  intro c d h
  apply Units.ext
  apply θ.injective
  rw [← recover,← recover,h]

lemma move (hθ : ∀ x, θ (θ x) = x^2) (c : Fˣ) (x : F) :
    U θ 0 x * D θ c = D θ c * U θ 0 (factor θ c * x) := by
  have ht := (map_ne_zero θ).mpr c.ne_zero
  apply GeneralLinearGroup.ext
  intro i j
  simp only [GeneralLinearGroup.coe_mul, U, lower, D, torus,
    GeneralLinearGroup.val_mkOfDetNeZero, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [diagonalEntries,factor,hθ] <;> field_simp

lemma twist_sq [CharP F 2] [Finite F] (m : ℕ) (hq : Nat.card F = 2^(2*m+1))
    (x : F) :
    iterateFrobenius F 2 (m+1) (iterateFrobenius F 2 (m+1) x) = x^2 := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hq
  rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add,
    show m+1+(m+1) = 2*m+1+1 by omega, pow_succ, ← hq, pow_mul,FiniteField.pow_card]

end Suzuki

variable [CharP F 2] [Finite F] [Nonempty ι]

/-- The estimate includes every central quotient of the displayed
matrix group. No simplicity or group order formula is used. -/
theorem suzuki_cover (m : ℕ) (hq : Nat.card F = 2^(2*m+1))
    (p : suzukiGroup F m →* S) (hp : Function.Surjective p)
    (hk : p.ker ≤ center (suzukiGroup F m))
    (ρ : S →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card S:ℝ) ≤ 32 * log (2*(Fintype.card ι:ℝ))^2 := by
  let θ := iterateFrobenius F 2 (m+1)
  have ht := Suzuki.twist_sq m hq
  have h := matrix_dilation (suzukiGroup F m)
    (Suzuki.U θ 0) (Suzuki.U_mem θ 0) (Suzuki.root_add θ) (Suzuki.root_injective θ)
    (Suzuki.factor θ) (Suzuki.factor_injective θ ht)
    (Suzuki.D θ) (Suzuki.D_mem θ) (Suzuki.move θ ht) p hp hk ρ hi hu
  norm_num at h
  exact h

theorem suzuki_order (m : ℕ) (hq : Nat.card F = 2^(2*m+1))
    (ρ : suzukiGroup F m →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card (suzukiGroup F m):ℝ) ≤ 32 * log (2*(Fintype.card ι:ℝ))^2 := by
  exact suzuki_cover m hq (MonoidHom.id _) Function.surjective_id (by simp) ρ hi hu

end LogRank.SimpleDegree
