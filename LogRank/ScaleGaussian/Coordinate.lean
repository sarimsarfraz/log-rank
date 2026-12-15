module

public import LogRank.ScaleGaussian.Recursion

/-!
# Orthogonality of the powers of a complex Gaussian coordinate
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleGaussian
open MeasureTheory Finset
open scoped Classical NNReal ComplexConjugate

/-- The normalized complex moment table, including absolute integrability. -/
structure Coordinate {X : Type} [MeasurableSpace X] (ν : Measure X) (g : X → ℂ) : Prop where
  finite : ∀ n m : ℕ, Integrable (fun x => g x ^ n * conj (g x) ^ m) ν
  moment : ∀ n m : ℕ, (∫ x, g x ^ n * conj (g x) ^ m ∂ν) =
    if n = m then (n.factorial : ℂ) else 0

namespace HalfMoments
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : HalfMoments μ)

omit [IsProbabilityMeasure μ] in
lemma mixed_conj (n : ℕ) : mixed μ 0 n 0 0 = conj (mixed μ n 0 0 0) := by
  simp only [mixed,← integral_conj,powers,pow_zero,one_mul,mul_one,map_pow]

lemma origin : mixed μ 0 0 0 0 = 1 := by simp [mixed_zero]

include h

lemma down (n m : ℕ) : mixed μ (n+1) m 0 0 = m * mixed μ n (m-1) 0 0 := by
  have hr := h.mixed_recursion n m 0 0
  simp only [Nat.cast_zero,mul_zero,zero_mul,zero_add,mul_assoc] at hr
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) hr

lemma mixed_value (n m : ℕ) :
    mixed μ n m 0 0 = if n = m then (n.factorial : ℂ) else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [origin]
    | succ m => simp [mixed_conj (m+1),h.down m 0]
  | succ n ih =>
    rw [h.down]
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel,ih]
      by_cases hn : n = m
      · subst m
        simp [Nat.factorial_succ]
      simp [hn]

lemma pair : Coordinate (μ.prod μ) coord := by
  constructor
  · intro n m
    have hi := h.mixed_integrable n m 0 0
    unfold powers at hi
    simpa only [pow_zero,mul_one] using hi
  intro n m
  simpa only [mixed,powers,pow_zero,mul_one] using h.mixed_value n m

end HalfMoments

lemma Coordinate.map {X : Type} [MeasurableSpace X] {ν : Measure X} {g : X → ℂ}
    (h : Coordinate ν g) (hg : Measurable g) :
    Coordinate (ν.map g) id := by
  constructor
  · intro n m
    exact (integrable_map_measure (by fun_prop) hg.aemeasurable).mpr (h.finite n m)
  intro n m
  rw [integral_map hg.aemeasurable (by fun_prop)]
  exact h.moment n m

end LogRank.ScaleGaussian
