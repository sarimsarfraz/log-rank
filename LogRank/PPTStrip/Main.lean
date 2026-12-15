module
public import LogRank.PPTStrip.Barrier

/-! Symmetric boundary comparison without a contour integral. -/
@[expose] public section
noncomputable section
namespace LogRank.PPTStrip
open Finset Filter
open scoped Classical ComplexConjugate Topology

open Complex
variable {F g : ℂ → ℂ} {s B : ℝ} {z : ℂ}

/-- If both edges agree up to the energy deficit of F, the boundary
value at zero is bounded by a symmetric average on the opposite edge.
The comparison B may be a supremum over a separate convex set. -/
theorem estimate (hs : 0 < s) (hf : Differentiable ℂ F) (hg : Differentiable ℂ g)
    (hF : Bound F) (hG : Bound g) (h0 : F 0 = 1)
    {d : ℂ} (hd : HasDerivAt F d 0) (hdrop : -(s^2) ≤ d.re)
    (hl : ∀ z : ℂ, z.re = 0 → ∃ a : ℝ, ‖g z - a‖^2 ≤ 2*(1-(F z).re))
    (hr : ∀ z : ℂ, z.re = 1/2 → ∃ a b : ℝ, a+b ≤ 2*B ∧
      ‖g z - a‖^2 ≤ 2*(1-(F z).re) ∧
      ‖g (conj z) - b‖^2 ≤ 2*(1-(F (conj z)).re)) :
    (g 0).re ≤ B + 2*s := by
  have hdif : Differentiable ℂ (barrier F g s B) := by
    unfold barrier
    fun_prop
  have hleft (w : ℂ) (hw : w.re = 0) : (barrier F g s B w).re ≤ 0 := by
    obtain ⟨a,ha⟩ := hl w hw
    have h := barrier_error (B := B) (by unfold InStrip; rw [hw]; norm_num) hs ha
    simpa [hw] using h
  have hright (w : ℂ) (hw : w.re = 1/2) :
      (barrier F g s B w).re + (barrier F g s B (conj w)).re ≤ 0 := by
    obtain ⟨a,b,hab,ha,hb⟩ := hr w hw
    have hw' : InStrip w := by unfold InStrip; rw [hw]; norm_num
    apply le_trans (add_le_add (barrier_error (B := B) hw' hs ha)
      (barrier_error (B := B) (show InStrip (conj w) from hw') hs hb))
    rw [conj_re,hw]
    nlinarith only [mul_le_mul_of_nonneg_left hab hs.le]
  have hk := boundary_deriv hdif (barrier_bounded hs hF hG)
    (fun w hw => add_nonpos (hleft w hw) (hleft (conj w) hw)) hright
    (by simp [barrier,h0]) (barrier_deriv hg hd)
  rw [sub_re,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,sub_re,
    ofReal_re,← ofReal_pow,ofReal_re] at hk
  apply le_of_mul_le_mul_left _ hs
  nlinarith only [hk,hdrop]

end LogRank.PPTStrip
