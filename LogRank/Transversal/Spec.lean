module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin

/-!
# A transversal obstruction to Booleanity with arbitrary coefficient magnitudes
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type} [Fintype I]

abbrev Bit := ZMod 2

def sign (e : Bit) : ℝ := if e = 0 then 1 else -1

/-- Evaluation on the Boolean input with ones at exactly Z.
The coefficients are those of square-free monomials. -/
def value (c : Finset X → ℝ) (Z : Finset X) : ℝ :=
  ∑ U ∈ Z.powerset, c U

/-- Choose one of three distinct labels in each block. -/
def word (a : I → Fin 3 → X) (x : I → Fin 3) : Finset X :=
  univ.image fun i => a i (x i)

def ground (a : I → Fin 3 → X) : Finset X :=
  univ.image (Function.uncurry a)

/-- Unary and pairwise contributions to the parity of the coefficient sign.
Directed interactions allow an arbitrary index type without choosing an order. -/
def Quadratic (e : (I → Fin 3) → Bit) : Prop :=
  ∃ (b : Bit) (p : I → Fin 3 → Bit) (q : I → I → Fin 3 → Fin 3 → Bit),
    ∀ x, e x = b + (∑ i, p i (x i)) + ∑ i, ∑ j, q i j (x i) (x j)

/-- Two output values are allowed. Only the subcube indexed by the
triples is tested, so terms involving any other variable are unrestricted. -/
def Obstruction : Prop :=
  ∀ {I X : Type} [Fintype I] [Nonempty I] (a : I → Fin 3 → X),
    Function.Injective (Function.uncurry a) →
    ∀ (c : Finset X → ℝ) (lo hi : ℝ),
    (∀ Z ⊆ ground a, value c Z = lo ∨ value c Z = hi) →
    (∀ U ⊆ ground a, c U ≠ 0 → U.card ≤ Fintype.card I) →
    (∀ U ⊆ ground a, c U ≠ 0 → U.card = Fintype.card I → ∃ x, U = word a x) →
    ¬ ∃ e, Quadratic e ∧ ∀ x, 0 < sign (e x) * c (word a x)

/-- Opposite corners of each two-choice box are compared coordinate by coordinate. -/
def Opposite (u v x y : I → Fin 3) : Prop :=
  ∀ i, x i = u i ∧ y i = v i ∨ x i = v i ∧ y i = u i

def BoxParity : Prop :=
  ∀ {I : Type} [Fintype I] (e : (I → Fin 3) → Bit), Quadratic e →
    ∃ u v : I → Fin 3, (∀ i, u i ≠ v i) ∧
      ∀ x y, Opposite u v x y → e x + e y = e u + e v

end LogRank.Transversal
