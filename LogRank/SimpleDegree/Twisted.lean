module
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

/-! Invertible matrices used in the twisted groups of relative rank one. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open Subgroup
open scoped Matrix

variable {F : Type} [Field F]


open Matrix

namespace Twisted

variable {n : ℕ}

def lower (M : Matrix (Fin n) (Fin n) F)
    (h : ∀ i j, i < j → M i j = 0) (hd : ∀ i, M i i = 1) :
    GeneralLinearGroup (Fin n) F :=
  GeneralLinearGroup.mkOfDetNeZero M (by
    rw [det_of_isLowerTriangular M (fun i j hij => h i j hij)]
    simp [hd])

def upper (M : Matrix (Fin n) (Fin n) F)
    (h : ∀ i j, j < i → M i j = 0) (hd : ∀ i, M i i = 1) :
    GeneralLinearGroup (Fin n) F :=
  GeneralLinearGroup.mkOfDetNeZero M (by
    rw [det_of_isUpperTriangular (M := M) (fun i j hij => h i j hij)]
    simp [hd])

def torus (d : Fin n → F) (hd : ∀ i, d i ≠ 0) : GeneralLinearGroup (Fin n) F :=
  GeneralLinearGroup.mkOfDetNeZero (diagonal d) (by
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr (fun i _ => hd i))

/-- Antidiagonal with every nonzero entry equal to a fixed sign. -/
def reversal (n : ℕ) (a : F) (ha : a * a = 1) : GeneralLinearGroup (Fin n) F :=
  let M : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => if i.rev = j then a else 0
  have h : M * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, sum_eq_single i.rev, Matrix.one_apply]
    · by_cases he : i = j <;> simp [M, he, ha]
    · intro k _ hk
      simp [M,hk.symm]
    · simp
  ⟨M,M,h,h⟩

end Twisted

end LogRank.SimpleDegree
