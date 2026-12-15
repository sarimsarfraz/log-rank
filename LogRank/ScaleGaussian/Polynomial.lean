module

public import LogRank.ScaleGaussian.Monomial

/-!
# The Fock product as an integral over independent coordinates
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleGaussian
open MeasureTheory Finset
open scoped Classical NNReal ComplexConjugate

open MvPolynomial
variable {Ω W : Type} [MeasurableSpace Ω] [Fintype W] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {g : Ω → ℂ}
  {p q r : MvPolynomial W ℝ}

def kernel (g : Ω → ℂ) (p q : MvPolynomial W ℝ) (x : W → Ω) : ℂ :=
  aeval (g ∘ x) p * conj (aeval (g ∘ x) q)

structure IntegralPair (ν : Measure Ω) (g : Ω → ℂ) (p q : MvPolynomial W ℝ) : Prop where
  finite : Integrable (kernel g p q) (Measure.pi (fun _ : W => ν))
  value : (∫ x, kernel g p q x ∂Measure.pi (fun _ : W => ν)) =
    (ScaleFock.inner p q : ℂ)

namespace IntegralPair

lemma mono_pair (h : Coordinate ν g) (e f : W →₀ ℕ) (c d : ℝ) :
    IntegralPair ν g (monomial e c) (monomial f d) := by
  have hk : kernel g (monomial e c) (monomial f d) =
      fun x => ((c:ℂ)*d)*block g e f x := funext (block_formula _ _ _ _ _)
  constructor
  · rw [hk]
    exact (block_integrable h e f).const_mul _
  rw [hk,integral_const_mul,block_integral h,block_result]

omit [IsProbabilityMeasure ν] in
lemma add_left (h : IntegralPair ν g p r) (k : IntegralPair ν g q r) :
    IntegralPair ν g (p+q) r := by
  have hk : kernel g (p+q) r = fun x => kernel g p r x + kernel g q r x :=
    funext fun _ => by simp only [kernel,map_add,add_mul]
  constructor
  · rw [hk]
    exact h.finite.add k.finite
  rw [hk,integral_add h.finite k.finite,h.value,k.value,ScaleFock.inner_add_left,
    Complex.ofReal_add]

omit [IsProbabilityMeasure ν] in
lemma add_right (h : IntegralPair ν g p q) (k : IntegralPair ν g p r) :
    IntegralPair ν g p (q+r) := by
  have hk : kernel g p (q+r) = fun x => kernel g p q x + kernel g p r x :=
    funext fun _ => by simp only [kernel,map_add,mul_add]
  constructor
  · rw [hk]
    exact h.finite.add k.finite
  rw [hk,integral_add h.finite k.finite,h.value,k.value,ScaleFock.inner_add_right,
    Complex.ofReal_add]

end IntegralPair

theorem Coordinate.integrate (h : Coordinate ν g) (p q : MvPolynomial W ℝ) :
    IntegralPair ν g p q := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    induction q using MvPolynomial.induction_on' with
    | monomial f c => exact IntegralPair.mono_pair h e f a c
    | add _ _ hh hk => exact hh.add_right hk
  | add _ _ hh hk => exact hh.add_left hk

end LogRank.ScaleGaussian
