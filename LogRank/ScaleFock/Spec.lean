module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# The real Fock inner product on finite-variable polynomials
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix
open scoped Classical Matrix

variable {W : Type} [Fintype W]

/-- The multi-index factorial. Zero exponents contribute one. -/
def factorial (e : W →₀ ℕ) : ℕ := ∏ w, (e w).factorial

/-- The squared norm of the monomial of exponent `e` is `factorial e`. -/
def inner (p q : MvPolynomial W ℝ) : ℝ :=
  ∑ e ∈ p.support, (factorial e : ℝ) * p.coeff e * q.coeff e

def linear (f : W → ℝ) : MvPolynomial W ℝ := ∑ w, C (f w) * X w

def direction (f : W → ℝ) (q : MvPolynomial W ℝ) :=
  ∑ w, C (f w) * pderiv w q

end LogRank.ScaleFock
