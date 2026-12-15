module
public import LogRank.PPTDual.Spec

/-! Improved constants in the boundary interpolation. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Dual
open Finset
open scoped Classical ComplexConjugate
open PPTStrip

open Complex
variable {F g : ℂ → ℂ} {B s : ℝ} {z : ℂ}

/-- Halving the penalty still suffices by the sharp scalar quadratic inequality. -/
def P (F g : ℂ → ℂ) (s B : ℝ) (z : ℂ) :=
  barrier F g s B z + (((2:ℝ)⁻¹:ℝ):ℂ) * ((s:ℂ)^2 * (z-z*z))

lemma P_derive (hg : Differentiable ℂ g) {d : ℂ} (hf : HasDerivAt F d 0) :
    HasDerivAt (P F g s B)
      ((s:ℂ)*(g 0-B)+d-(s:ℂ)^2 + (((2:ℝ)⁻¹:ℝ):ℂ) * (s:ℂ)^2) 0 := by
  have hi := hasDerivAt_id' (0:ℂ)
  have hh := ((hi.sub (hi.fun_mul hi)).const_mul ((s:ℂ)^2)).const_mul (((2:ℝ)⁻¹:ℝ):ℂ)
  simpa only [zero_mul,mul_zero,add_zero,sub_zero,mul_one] using! (barrier_deriv (s := s) (B := B) hg hf).add hh

lemma P_at (hz : InStrip z) (hs : 0 < s) (a : ℝ) :
    (P F g s B z).re ≤ s*z.re*(a-B) + s*‖z‖*‖g z - a‖ +
      ((F z).re-1) - (s*‖z‖)^2 / 2 := by
  have he : (s:ℂ)*z*(g z-B) = s*z*((a:ℂ)-B) + s*z*(g z-a) := by ring
  have hn := re_le_norm ((s:ℂ)*z*(g z-a))
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] at hn
  have ha : ((s:ℂ)*z*((a:ℂ)-B)).re = s*z.re*(a-B) := by simp [mul_re]
  rw [P,barrier,he,add_re,re_ofReal_mul,sub_re,add_re,add_re,sub_re,one_re,ha]
  linarith only [hn,penalty (s := s) hz]

lemma P_bounded (hs : 0 < s) (hf : Bound F) (hg : Bound g) :
    ∃ M : ℝ, ∀ z, InStrip z → (P F g s B z).re ≤ M := by
  obtain ⟨M,hM⟩ := hf
  obtain ⟨N,hN⟩ := hg
  refine ⟨M+(N+|B|)^2,fun w hw => (P_at hw hs B).trans ?_⟩
  have h := (norm_sub_le (g w) (B:ℂ)).trans (add_le_add_left (hN w hw) _)
  rw [Complex.norm_real,Real.norm_eq_abs] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ s * ‖w‖ by positivity)
  have hm := (re_le_norm (F w)).trans (hM w hw)
  nlinarith only [hh,hm,sq_nonneg (s*‖w‖-(N+|B|)),sq_nonneg (N+|B|)]

lemma P_error (hz : InStrip z) (hs : 0 < s) {a : ℝ}
    (he : ‖g z - a‖^2 ≤ 2*(1-(F z).re)) :
    (P F g s B z).re ≤ s*z.re*(a-B) := by
  refine (P_at hz hs a).trans ?_
  nlinarith only [he,sq_nonneg (s*‖z‖-‖g z-a‖)]

end LogRank.PPT.Dual
