module

public import LogRank.ScaleFock.Independent

/-!
# Tested Fock pairings of vector-valued polynomial factors
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock
open scoped Classical Matrix

variable {I J W Z : Type} [Fintype I] [Fintype J] [Fintype W]

/-- The moment matrix of two formal products with values in a common coordinate space. -/
def productMat (f : I → Z → MvPolynomial W ℝ) (g : J → Z → MvPolynomial W ℝ) :
    Matrix (I → Z) (J → Z) ℝ :=
  Matrix.of fun a b => inner (∏ i, f i (a i)) (∏ j, g j (b j))

variable [Fintype Z] [DecidableEq I] [DecidableEq J]

/-- Trace against an arbitrary rectangular test of the compatible shape. -/
def test (A : Matrix (J → Z) (I → Z) ℝ) (f : I → Z → MvPolynomial W ℝ)
    (g : J → Z → MvPolynomial W ℝ) : ℝ :=
  ∑ a, ∑ b, A b a * productMat f g a b

end LogRank.ScaleAffine
