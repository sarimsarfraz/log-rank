module
public import LogRank.PPTDual.Analytic

/-!
# A strip penalty allowing quadratic growth of the second moment
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Weighted
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open PPTStrip Complex

variable {z : ℂ} {s C U B : ℝ} {F g : ℂ → ℂ}

def r (z : ℂ) := z-z*z

lemma quadratic (hz : InStrip z) : ‖z‖^2 ≤ (r z).re := by
  simpa only [r,one_pow,one_mul,ofReal_one] using penalty (s:=1) hz

lemma quartic (hz : InStrip z) : (‖z‖^2)^2 ≤ (r z * r z + r z).re := by
  have h : |1-2*z.re| ≤ 1 := abs_le.mpr ⟨by linarith [hz.2],by linarith [hz.1]⟩
  have hi : |(r z).im| ≤ ‖z‖ := by
    rw [show (r z).im = (1-2*z.re)*z.im by unfold r; rw [sub_im,mul_im]; ring, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (abs_im_le_norm z)
  have hi' := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hi'
  rw [add_re,mul_re]
  have hr := quadratic hz
  nlinarith only [hr,hi',pow_le_pow_left₀ (sq_nonneg _) hr 2]

/-- A quadratic penalty for constant cost, with an additional quartic penalty
when the cost bound grows along the boundary. -/
def Q (F g : ℂ → ℂ) (s B C U : ℝ) (z : ℂ) :=
  (s:ℂ)*z*(g z - B) + (F z - 1) -
    ((s^2/2:ℝ):ℂ) * ((C:ℂ) * r z + (U:ℂ) * (r z * r z + r z))

lemma Q_derive (hg : Differentiable ℂ g) {d : ℂ} (hf : HasDerivAt F d 0) :
    HasDerivAt (Q F g s B C U)
      ((s:ℂ)*(g 0-B)+d-((s^2/2:ℝ):ℂ)*((C:ℂ)+U)) 0 := by
  have hi := hasDerivAt_id' (0:ℂ)
  have hr : HasDerivAt r 1 0 := by simpa [r] using! hi.sub (hi.fun_mul hi)
  have hu : HasDerivAt (fun z => r z * r z + r z) 1 0 := by
    simpa [r] using! (hr.fun_mul hr).add hr
  have hh := (((hi.const_mul (s:ℂ)).fun_mul ((hg 0).hasDerivAt.sub_const (B:ℂ))).add
    (hf.sub_const 1)).sub (((hr.const_mul (C:ℂ)).add
      (hu.const_mul (U:ℂ))).const_mul ((s^2/2:ℝ):ℂ))
  simpa only [zero_mul,mul_zero,mul_one,add_zero,sub_zero] using! hh

lemma Q_at (hz : InStrip z) (hs : 0 < s) (hc : 0 ≤ C) (hu : 0 ≤ U) (a : ℝ) :
    (Q F g s B C U z).re ≤ s*z.re*(a-B) + s*‖z‖*‖g z - a‖ +
      ((F z).re-1) - (s*‖z‖)^2/2 * (C + U*‖z‖^2) := by
  have he : (s:ℂ)*z*(g z-B) = s*z*((a:ℂ)-B) + s*z*(g z-a) := by ring
  rw [Q,he,sub_re,add_re,add_re,sub_re,one_re,re_ofReal_mul,add_re,re_ofReal_mul,re_ofReal_mul]
  apply sub_le_sub
  · apply add_le_add_left
    have hn := re_le_norm ((s:ℂ)*z*(g z-a))
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] at hn
    apply add_le_add _ hn
    simp [mul_re]
  calc
    _ = s^2/2 * (C * ‖z‖^2 + U * (‖z‖^2)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (quadratic hz) hc)
      (mul_le_mul_of_nonneg_left (quartic hz) hu)) (by positivity)

lemma absorb {x y c d : ℝ} (hc : 0 < c) (he : y^2 ≤ c*(2*d)) :
    x*y ≤ d + x^2/2 * c := by
  apply le_of_mul_le_mul_left _ hc
  nlinarith only [he, sq_nonneg (x*c-y)]

lemma Q_error (hz : InStrip z) (hs : 0 < s) (hc : 0 < C) (hu : 0 ≤ U) {a : ℝ}
    (he : ‖g z - a‖^2 ≤ (C+U*‖z‖^2)*(2*(1-(F z).re))) :
    (Q F g s B C U z).re ≤ s*z.re*(a-B) := by
  refine (Q_at hz hs hc.le hu a).trans ?_
  linarith only [absorb (x:=s*‖z‖) (by positivity) he]

lemma Q_bounded (hs : 0 < s) (hc : 0 < C) (hu : 0 ≤ U) (hf : Bound F) (hg : Bound g) :
    ∃ M : ℝ, ∀ z, InStrip z → (Q F g s B C U z).re ≤ M := by
  obtain ⟨M,hM⟩ := hf
  obtain ⟨N,hN⟩ := hg
  let d := (N+|B|)^2/(2*C)
  refine ⟨M+d,fun w hw => (Q_at hw hs hc.le hu B).trans ?_⟩
  have h := (norm_sub_le (g w) (B:ℂ)).trans (add_le_add_left (hN w hw) _)
  rw [Complex.norm_real,Real.norm_eq_abs] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ s * ‖w‖ by positivity)
  have hm := (re_le_norm (F w)).trans (hM w hw)
  have he : (N+|B|)^2 ≤ C*(2*d) := by unfold d; field_simp; exact le_rfl
  have he' := absorb (x:=s*‖w‖) hc he
  have hu' : 0 ≤ (s*‖w‖)^2/2*(U*‖w‖^2) := by positivity
  linarith only [hh,hm,he',hu']

end LogRank.PPT.Weighted
