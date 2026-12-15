module

public import LogRank.ScaleGaussian.Real
public import LogRank.ScaleGaussian.Matrix

/-!
# Gaussian integration of holomorphic polynomials with real coefficients
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleGaussian
open MeasureTheory Finset
open scoped Classical NNReal ComplexConjugate

open MvPolynomial Matrix
open scoped Matrix.Norms.Elementwise

variable {W I J : Type} [Fintype W] [Fintype I] [Fintype J]

/-- The independent pair implementation of the complex law. -/
theorem integral_pair (p q : MvPolynomial W ℝ) :
    Integrable (fun x : W → ℝ × ℝ => aeval (coord ∘ x) p * conj (aeval (coord ∘ x) q))
      (Measure.pi (fun _ : W => half.prod half)) ∧
    (∫ x : W → ℝ × ℝ, aeval (coord ∘ x) p * conj (aeval (coord ∘ x) q)
      ∂Measure.pi (fun _ : W => half.prod half)) = (ScaleFock.inner p q : ℂ) :=
  ⟨(half_moments.pair.integrate p q).finite,(half_moments.pair.integrate p q).value⟩

theorem integrable_aeval (p q : MvPolynomial W ℝ) :
    Integrable (fun z : W → ℂ => aeval z p * conj (aeval z q)) (law W) :=
  (circular_moments.integrate p q).finite

/-- The expectation is precisely the real coefficient pairing, hence real. -/
theorem integral_aeval (p q : MvPolynomial W ℝ) :
    (∫ z : W → ℂ, aeval z p * conj (aeval z q) ∂law W) = (ScaleFock.inner p q : ℂ) :=
  (circular_moments.integrate p q).value

theorem integrable_cross (p : I → MvPolynomial W ℝ) (q : J → MvPolynomial W ℝ) :
    Integrable (cross p q) (law W) :=
  cross_integrable circular_moments p q

theorem integral_cross (p : I → MvPolynomial W ℝ) (q : J → MvPolynomial W ℝ) :
    (∫ z : W → ℂ, cross p q z ∂law W) =
      Matrix.of fun i j => (ScaleFock.inner (p i) (q j) : ℂ) :=
  cross_integral circular_moments p q

#print axioms integral_pair
#print axioms integrable_aeval
#print axioms integral_aeval
#print axioms integral_cross

end LogRank.ScaleGaussian
