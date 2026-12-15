module

public import LogRank.ScaleGaussian.Coordinate
public import LogRank.ScaleFock.Bilinear

/-!
# Products of coordinate moments and multi-index factorials
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleGaussian
open MeasureTheory Finset
open scoped Classical NNReal ComplexConjugate

open MvPolynomial
variable {Ω W : Type} [MeasurableSpace Ω] [Fintype W] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {g : Ω → ℂ}

def block (g : Ω → ℂ) (e f : W →₀ ℕ) (x : W → Ω) : ℂ :=
  ∏ w, g (x w) ^ e w * conj (g (x w)) ^ f w

lemma block_integrable (h : Coordinate ν g) (e f : W →₀ ℕ) :
    Integrable (block g e f) (Measure.pi (fun _ : W => ν)) :=
  Integrable.fintype_prod (f := fun w x => g x ^ e w * conj (g x) ^ f w)
    (fun _ => h.finite _ _)

lemma block_integral (h : Coordinate ν g) (e f : W →₀ ℕ) :
    (∫ x, block g e f x ∂Measure.pi (fun _ : W => ν)) =
    if f = e then (ScaleFock.factorial e : ℂ) else 0 := by
  rw [show block g e f = fun x => ∏ w, g (x w) ^ e w * conj (g (x w)) ^ f w from rfl,
    integral_fintype_prod_eq_prod (fun w x => g x ^ e w * conj (g x) ^ f w)]
  simp_rw [h.moment]
  by_cases he : f = e
  · subst f
    simp [ScaleFock.factorial]
  rw [ite_eq_right he]
  obtain ⟨w,hw⟩ : ∃ w, e w ≠ f w := by
    by_contra! hh
    exact he (Finsupp.ext hh).symm
  exact prod_eq_zero (mem_univ w) (ite_eq_right hw)

omit [MeasurableSpace Ω] in
lemma block_formula (g : Ω → ℂ) (e f : W →₀ ℕ) (r s : ℝ) (x : W → Ω) :
    aeval (g ∘ x) (monomial e r) * conj (aeval (g ∘ x) (monomial f s)) =
    ((r:ℂ)*s)*block g e f x := by
  rw [aeval_monomial,aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),map_mul,map_prod]
  simp only [block,prod_mul_distrib,map_pow,Function.comp_apply,
    show ∀ t : ℝ, (algebraMap ℝ ℂ) t = (t:ℂ) from fun _ => rfl,Complex.conj_ofReal]
  ring

lemma block_result (e f : W →₀ ℕ) (r s : ℝ) :
    ((r:ℂ)*s)*(if f = e then (ScaleFock.factorial e : ℂ) else 0) =
    (ScaleFock.inner (monomial e r) (monomial f s) : ℂ) := by
  rw [ScaleFock.inner_monomial,coeff_monomial]
  by_cases h : f = e
  · rw [ite_eq_left h,ite_eq_left h]
    push_cast
    ring
  simp [h]

end LogRank.ScaleGaussian
