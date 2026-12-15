module
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Hyperbolic forms and determinant-one isometry groups

The underlying vector is written as three blocks (x,y,z). The first
two have the same dimension. The auxiliary tail function does not
have to be nondegenerate.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Subgroup Real
open scoped Classical Matrix MatrixGroups commutatorElement

variable {n t F ι : Type} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
  [Field F] [Fintype ι] [DecidableEq ι]

open Matrix

abbrev Index (n t : Type) := (n ⊕ n) ⊕ t

def pair (σ : F →+* F) (x y : n → F) : F := (σ ∘ x) ⬝ᵥ y

def preserving (P : (n → F) → (n → F) → F) : Subgroup (SpecialLinearGroup n F) where
  carrier := {A | ∀ x y, P (A • x) (A • y) = P x y}
  one_mem' := by simp
  mul_mem' {A B} ha hb x y := by rw [mul_smul,mul_smul,ha,hb]
  inv_mem' {A} ha x y := by simpa only [smul_inv_smul] using (ha (A⁻¹ • x) (A⁻¹ • y)).symm

def left (x : Index n t → F) : n → F := fun i => x (.inl (.inl i))
def right (x : Index n t → F) : n → F := fun i => x (.inl (.inr i))
def tail (x : Index n t → F) : t → F := fun j => x (.inr j)

/-- Characteristic-free hyperbolic quadratic form with a tail. -/
def quadratic (q : (t → F) → F) (x : Index n t → F) : F :=
  left x ⬝ᵥ right x + q (tail x)

/-- Twisted pairing plus its conjugate transpose and a residual form. -/
def hermitian (σ : F →+* F) (c : F) (h : (t → F) → (t → F) → F)
    (x y : Index n t → F) : F :=
  c * pair σ (left x) (right y) + σ (c * pair σ (left y) (right x)) + h (tail x) (tail y)

def orthogonal (n : Type) [Fintype n] [DecidableEq n] (q : (t → F) → F) :
    Subgroup (SpecialLinearGroup (Index n t) F) :=
  preserving fun x _ => quadratic q x

def unitary (n : Type) [Fintype n] [DecidableEq n]
    (σ : F →+* F) (c : F) (h : (t → F) → (t → F) → F) :
    Subgroup (SpecialLinearGroup (Index n t) F) :=
  preserving (hermitian σ c h)

/-- A simultaneous estimate for every central quotient, including
the group itself by the identity map. -/
def QuotientOrder (G : Type) [Group G] (C : ℝ) : Prop :=
  ∀ (S ι : Type) [Group S] [Fintype ι] [DecidableEq ι] [Nonempty ι],
    ∀ p : G →* S, Function.Surjective p → p.ker ≤ center G →
    ∀ ρ : S →* Matrix ι ι ℂ, Function.Injective ρ → (∀ g, ρ g⁻¹ = (ρ g)ᴴ) →
      log (Nat.card S : ℝ) ≤ C * log (2*(Fintype.card ι:ℝ))^2

end LogRank.ClassicalDegree
