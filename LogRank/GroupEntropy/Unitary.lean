module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Unitary matrix representations and their character tables

The data of a full table consist of positive-dimensional unitary
representations with orthonormal characters whose squared degrees sum
to the group order. Tensor multiplicities are derived from these data.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy

open Finset
open scoped Matrix ComplexConjugate Classical

/-- A unitary representation in a specified finite orthonormal basis. -/
structure URep (G : Type) [Group G] (ι : Type) [Fintype ι] [DecidableEq ι] where
  mat : G →* Matrix ι ι ℂ
  inv : ∀ g, mat g⁻¹ = (mat g)ᴴ

namespace URep

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι] (U : URep G ι)

def chi (g : G) : ℂ := (U.mat g).trace

@[simp] theorem chi_one : U.chi 1 = Fintype.card ι := by
  rw [chi,map_one,Matrix.trace_one]

theorem chi_inv (g : G) : U.chi g⁻¹ = conj (U.chi g) := by
  rw [chi,inv,Matrix.trace_conjTranspose]
  rfl

theorem chi_mul_comm (g h : G) : U.chi (g*h) = U.chi (h*g) := by
  simp only [chi,map_mul,Matrix.trace_mul_comm (U.mat g) (U.mat h)]

theorem chi_conj (g h : G) : U.chi (g*h*g⁻¹) = U.chi h := by
  rw [chi_mul_comm,inv_mul_cancel_left]

end URep

/-- An orthonormal system with complete degree count. -/
structure Table (G A : Type) [Group G] [Fintype G] [Fintype A] where
  dim : A → ℕ
  pos : ∀ a, 1 ≤ dim a
  rep : ∀ a, URep G (Fin (dim a))
  orth : ∀ a b, ∑ g, (rep a).chi g * conj ((rep b).chi g) =
    if a = b then (Fintype.card G : ℂ) else 0
  complete : ∑ a, (dim a)^2 = Fintype.card G

namespace Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

abbrev chi (a : A) : G → ℂ := (P.rep a).chi

@[simp] theorem chi_one (a : A) : P.chi a 1 = P.dim a := by
  simp [chi]

end Table

end LogRank.GroupEntropy
