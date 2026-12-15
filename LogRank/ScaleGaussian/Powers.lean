module

public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Mixed powers of one complex coordinate and its two real components
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleGaussian
open MeasureTheory Finset
open scoped Classical NNReal ComplexConjugate

/-- An independent pair of real coordinates gives one complex coordinate. -/
def coord (x : ℝ × ℝ) : ℂ := (x.1 : ℂ) + Complex.I*x.2

lemma measurable_coord : Measurable coord := by unfold coord; fun_prop

/-- The real moment recursion for variance one half. -/
structure HalfMoments (μ : Measure ℝ) : Prop where
  finite : ∀ n : ℕ, Integrable (fun x : ℝ => x^n) μ
  step : ∀ n : ℕ, 2 * (∫ x, x^(n+1) ∂μ) = n * (∫ x, x^(n-1) ∂μ)

def powers (n m a b : ℕ) (x : ℝ × ℝ) : ℂ :=
  coord x ^ n * conj (coord x) ^ m * x.1 ^ a * x.2 ^ b

def mixed (μ : Measure ℝ) (n m a b : ℕ) :=
  ∫ x, powers n m a b x ∂μ.prod μ

lemma p_zero (a b : ℕ) :
    powers 0 0 a b = fun x => (x.1 : ℂ)^a * (x.2 : ℂ)^b := by
  funext x
  simp [powers]

lemma p_left (n m a b : ℕ) :
    powers (n+1) m a b =
      fun x => powers n m (a+1) b x + Complex.I * powers n m a (b+1) x := by
  funext x
  simp only [powers,pow_succ,coord]
  ring

lemma p_right (n m a b : ℕ) :
    powers n (m+1) a b =
      fun x => powers n m (a+1) b x - Complex.I * powers n m a (b+1) x := by
  funext x
  simp only [powers,pow_succ,coord,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

namespace HalfMoments
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : HalfMoments μ)

lemma mixed_zero (a b : ℕ) :
    mixed μ 0 0 a b = (∫ x, x^a ∂μ : ℝ) * ((∫ x, x^b ∂μ : ℝ) : ℂ) := by
  rw [mixed,p_zero,integral_prod_mul (fun x : ℝ => (x:ℂ)^a) (fun x : ℝ => (x:ℂ)^b)]
  simp_rw [← Complex.ofReal_pow,integral_complex_ofReal]

include h
omit [IsProbabilityMeasure μ]

lemma power_integrable (n : ℕ) : Integrable (fun x : ℝ => (x:ℂ)^n) μ := by
  simp_rw [← Complex.ofReal_pow]
  exact (h.finite n).ofReal

lemma mixed_integrable (n m a b : ℕ) : Integrable (powers n m a b) (μ.prod μ) := by
  induction n generalizing a b with
  | zero =>
    induction m generalizing a b with
    | zero =>
      rw [p_zero]
      exact (h.power_integrable a).mul_prod (h.power_integrable b)
    | succ m ih =>
      rw [p_right]
      exact (ih (a+1) b).sub ((ih a (b+1)).const_mul _)
  | succ n ih =>
    rw [p_left]
    exact (ih (a+1) b).add ((ih a (b+1)).const_mul _)

lemma left_step (n m a b : ℕ) :
    mixed μ (n+1) m a b = mixed μ n m (a+1) b + Complex.I * mixed μ n m a (b+1) := by
  rw [mixed,p_left,integral_add (h.mixed_integrable _ _ _ _)
    ((h.mixed_integrable _ _ _ _).const_mul _),integral_const_mul]
  rfl

lemma right_step (n m a b : ℕ) :
    mixed μ n (m+1) a b = mixed μ n m (a+1) b - Complex.I * mixed μ n m a (b+1) := by
  rw [mixed,p_right,integral_sub (h.mixed_integrable _ _ _ _)
    ((h.mixed_integrable _ _ _ _).const_mul _),integral_const_mul]
  rfl

end HalfMoments
end LogRank.ScaleGaussian
