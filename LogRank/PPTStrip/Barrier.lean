module
public import LogRank.PPTStrip.Maximum
public import Mathlib.Tactic.Ring

/-! A quadratic penalty absorbs the two commutator errors. -/
@[expose] public section
noncomputable section
namespace LogRank.PPTStrip
open Finset Filter
open scoped Classical ComplexConjugate Topology

open Complex
variable {F g : ℂ → ℂ} {s B : ℝ} {z : ℂ}

def barrier (F g : ℂ → ℂ) (s B : ℝ) (z : ℂ) :=
  (s:ℂ)*z*(g z - B) + (F z - 1) - (s:ℂ)^2 * (z-z*z)

lemma barrier_deriv (hg : Differentiable ℂ g) {d : ℂ} (hf : HasDerivAt F d 0) :
    HasDerivAt (barrier F g s B) ((s:ℂ)*(g 0-B) + d - (s:ℂ)^2) 0 := by
  have hid := hasDerivAt_id' (0:ℂ)
  have hh := (((hid.const_mul (s:ℂ)).fun_mul ((hg 0).hasDerivAt.sub_const (B:ℂ))).add
    (hf.sub_const 1)).sub ((hid.sub (hid.fun_mul hid)).const_mul ((s:ℂ)^2))
  simpa using! hh

lemma penalty (hz : InStrip z) : (s * ‖z‖)^2 ≤ ((s:ℂ)^2 * (z-z*z)).re := by
  rw [mul_pow,Complex.sq_norm,normSq_apply,← ofReal_pow,mul_re,ofReal_re,
    ofReal_im,zero_mul,sub_zero,sub_re,mul_re]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [hz.1,hz.2] : z.re*z.re+z.im*z.im ≤ z.re - (z.re*z.re-z.im*z.im))
    (sq_nonneg s)

lemma barrier_at (hz : InStrip z) (hs : 0 < s) (a : ℝ) :
    (barrier F g s B z).re ≤ s*z.re*(a-B) + s*‖z‖*‖g z - a‖ +
      ((F z).re-1) - (s*‖z‖)^2 := by
  have he : (s:ℂ)*z*(g z-B) = s*z*((a:ℂ)-B) + s*z*(g z-a) := by ring
  rw [barrier,he,sub_re,add_re,add_re,sub_re,one_re]
  apply sub_le_sub _ (penalty hz)
  apply add_le_add_left
  have hn := re_le_norm ((s:ℂ)*z*(g z-a))
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] at hn
  apply add_le_add _ hn
  simp [mul_re]

lemma barrier_bounded (hs : 0 < s) (hf : Bound F) (hg : Bound g) :
    ∃ M : ℝ, ∀ z, InStrip z → (barrier F g s B z).re ≤ M := by
  obtain ⟨M,hM⟩ := hf
  obtain ⟨N,hN⟩ := hg
  refine ⟨M+(N+|B|)^2,fun w hw => (barrier_at hw hs B).trans ?_⟩
  have h := (norm_sub_le (g w) (B:ℂ)).trans (add_le_add_left (hN w hw) _)
  rw [Complex.norm_real,Real.norm_eq_abs] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ s * ‖w‖ by positivity)
  have hm := (re_le_norm (F w)).trans (hM w hw)
  nlinarith only [hh,hm,sq_nonneg (s*‖w‖-(N+|B|)),sq_nonneg (s*‖w‖),sq_nonneg (N+|B|)]

/-- At the left edge the choice of real part a is free. -/
lemma barrier_error (hz : InStrip z) (hs : 0 < s) {a : ℝ}
    (he : ‖g z - a‖^2 ≤ 2*(1-(F z).re)) :
    (barrier F g s B z).re ≤ s*z.re*(a-B) := by
  refine (barrier_at hz hs a).trans ?_
  nlinarith only [he,sq_nonneg (s*‖z‖-‖g z-a‖),sq_nonneg (s*‖z‖)]

end LogRank.PPTStrip
