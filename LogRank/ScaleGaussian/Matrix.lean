module

public import LogRank.ScaleGaussian.Polynomial
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Bochner integration of rectangular polynomial moments
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleGaussian
open MeasureTheory Finset
open scoped Classical NNReal ComplexConjugate

open MvPolynomial Matrix
open scoped Matrix.Norms.Elementwise

variable {Ω W I J : Type} [MeasurableSpace Ω] [Fintype W] [Fintype I] [Fintype J]
  {ν : Measure Ω} {g : Ω → ℂ} {F : Ω → Matrix I J ℂ}

/-- Use the sup norm on both finite coordinate sets for matrix integrability. -/
scoped instance matrixContinuousENorm : ContinuousENorm (Matrix I J ℂ) :=
  inferInstanceAs (ContinuousENorm (I → J → ℂ))

lemma matrix_integrable (h : ∀ i j, Integrable (fun x => F x i j) ν) :
    Integrable F ν := by
  change Integrable (fun x i j => F x i j) ν
  exact .of_eval fun i => .of_eval (h i)

lemma integral_apply (h : Integrable F ν) (i : I) (j : J) :
    (∫ x, F x ∂ν) i j = ∫ x, F x i j ∂ν := by
  let a : (I → J → ℂ) →L[ℝ] (J → ℂ) := ContinuousLinearMap.proj i
  let b : (J → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj j
  have ht : Integrable (fun x i j => F x i j) ν := h
  exact ((b.comp a).integral_comp_comm ht).symm

/-- An outer product with conjugation on the columns. -/
def cross (p : I → MvPolynomial W ℝ) (q : J → MvPolynomial W ℝ)
    (z : W → ℂ) : Matrix I J ℂ :=
  Matrix.of fun i j => aeval z (p i) * conj (aeval z (q j))

variable [IsProbabilityMeasure ν] (h : Coordinate ν g)
  (p : I → MvPolynomial W ℝ) (q : J → MvPolynomial W ℝ)
include h

lemma cross_integrable : Integrable (fun x : W → Ω => cross p q (g ∘ x))
    (Measure.pi (fun _ : W => ν)) :=
  matrix_integrable fun i j => (h.integrate (p i) (q j)).finite

theorem cross_integral :
    (∫ x : W → Ω, cross p q (g ∘ x) ∂Measure.pi (fun _ : W => ν)) =
    Matrix.of fun i j => (ScaleFock.inner (p i) (q j) : ℂ) := by
  ext i j : 1
  rw [integral_apply (cross_integrable h p q)]
  exact (h.integrate (p i) (q j)).value

end LogRank.ScaleGaussian
