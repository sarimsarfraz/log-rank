module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import LogRank.ScaleGaussian.Derivatives
public import LogRank.ScaleGaussian.Coordinate

/-!
# The independent real and imaginary Gaussian laws
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleGaussian
open MeasureTheory Finset
open scoped Classical NNReal ComplexConjugate

open ProbabilityTheory

/-- Both parts are real Gaussians of mean zero and variance one half. -/
abbrev half : Measure ℝ := gaussianReal 0 (1/2 : ℝ≥0)

/-- The real product law transported by the complex coordinate map. -/
abbrev circular : Measure ℂ := (half.prod half).map coord

/-- Each coordinate has its own independent real pair. -/
abbrev law (W : Type) [Fintype W] : Measure (W → ℂ) :=
  Measure.pi fun _ : W => circular

def tilted (n : ℕ) (t : ℝ) := ∫ x, x^n * Real.exp (t*x) ∂half

lemma tilted_zero : tilted 0 = fun t => Real.exp (t*t/4) := by
  have h : tilted 0 = mgf (fun x => x) half := by
    funext t
    simp [tilted,mgf]
  rw [h,half,mgf_fun_id_gaussianReal]
  funext t
  congr 1
  norm_num
  ring

lemma half_moments : HalfMoments half := by
  have ht (t : ℝ) : t ∈ interior (integrableExpSet (fun x : ℝ => x) half) := by
    simp [half]
  have hh (n : ℕ) (t : ℝ) : HasDerivAt (tilted n) (tilted (n+1) t) t :=
    hasDerivAt_integral_pow_mul_exp_real (ht t) n
  refine ⟨integrable_pow_of_mem_interior_integrableExpSet (ht 0),?_⟩
  intro n
  simpa [tilted] using derivative_step tilted hh tilted_zero n 0

theorem circular_moments : Coordinate circular id :=
  half_moments.pair.map measurable_coord

lemma law_probability (W : Type) [Fintype W] : IsProbabilityMeasure (law W) :=
  inferInstance

#print axioms circular_moments

end LogRank.ScaleGaussian
