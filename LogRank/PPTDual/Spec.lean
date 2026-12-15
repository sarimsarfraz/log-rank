module
public import LogRank.PPTStrip.Main

/-! A convex family of analytic certificates on the strip. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Dual
open Finset
open scoped Classical ComplexConjugate
open PPTStrip

variable {f g : ℂ → ℝ} {d e c : ℝ}

/-- An analytic certificate for an upper bound on the right edge.
The function f is a signed excess, d a lower bound on a real derivative. -/
def Certificate (f : ℂ → ℝ) (d : ℝ) : Prop :=
  ∃ (P : ℂ → ℂ) (a : ℂ), Differentiable ℂ P ∧
    (∃ B : ℝ, ∀ z, InStrip z → (P z).re ≤ B) ∧
    (P 0).re = 0 ∧ HasDerivAt P a 0 ∧ d ≤ a.re ∧
    (∀ z : ℂ, z.re = 0 → (P z).re ≤ 0) ∧
    ∀ z : ℂ, z.re = 1/2 → (P z).re + (P (conj z)).re ≤ - f z

namespace Certificate

lemma add (hf : Certificate f d) (hg : Certificate g e) :
    Certificate (fun z => f z + g z) (d+e) := by
  obtain ⟨P,a,hp,⟨A,hA⟩,hp0,hd,ha,hl,hr⟩ := hf
  obtain ⟨Q,b,hq,⟨B,hB⟩,hq0,he,hb,hl',hr'⟩ := hg
  refine ⟨_,_,hp.add hq,⟨A+B,fun z hz => ?_⟩,?_,hd.add he,?_,?_,?_⟩
  · exact add_le_add (hA z hz) (hB z hz)
  · simp only [Pi.add_apply,Complex.add_re,hp0,hq0,add_zero]
  · exact add_le_add ha hb
  · exact fun z hz => add_nonpos (hl z hz) (hl' z hz)
  · intro z hz
    simp only [Pi.add_apply,Complex.add_re]
    linarith only [hr z hz,hr' z hz]

lemma scale (hf : Certificate f d) (hc : 0 ≤ c) :
    Certificate (fun z => c * f z) (c*d) := by
  obtain ⟨P,a,hp,⟨A,hA⟩,hp0,hd,ha,hl,hr⟩ := hf
  refine ⟨fun z => c * P z,_,(differentiable_const _).mul hp,⟨c*A,?_⟩,?_,
    hd.const_mul (c:ℂ),?_,?_,?_⟩
  · intro z hz
    rw [Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (hA z hz) hc
  · rw [Complex.re_ofReal_mul,hp0,mul_zero]
  · rw [Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left ha hc
  · intro z hz
    rw [Complex.re_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hc (hl z hz)
  · intro z hz
    rw [Complex.re_ofReal_mul,Complex.re_ofReal_mul,← mul_add,← mul_neg]
    exact mul_le_mul_of_nonneg_left (hr z hz) hc

lemma const (c : ℝ) : Certificate (fun _ => -c) c := by
  refine ⟨fun z => (c:ℂ)*z,_,(differentiable_const _).mul differentiable_id,
    ⟨|c|,fun z hz => ?_⟩,by simp,(hasDerivAt_id' (0:ℂ)).const_mul (c:ℂ),by simp,?_,?_⟩
  · rw [Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) hz.1).trans
      (mul_le_of_le_one_right (abs_nonneg _) (by linarith [hz.2]))
  · intro z hz
    simp only [Complex.re_ofReal_mul,hz,mul_zero,le_refl]
  · intro z hz
    rw [Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.conj_re,hz]
    linarith

lemma shift (hf : Certificate f d) (c : ℝ) : Certificate (fun z => f z - c) (d+c) := by
  simpa only [sub_eq_add_neg] using hf.add (const c)

lemma mono (hf : Certificate f d) (hfg : ∀ z : ℂ, z.re = 1/2 → g z ≤ f z)
    (hed : e ≤ d) : Certificate g e := by
  obtain ⟨P,a,hp,hA,hp0,hd,ha,hl,hr⟩ := hf
  exact ⟨P,a,hp,hA,hp0,hd,hed.trans ha,hl,fun z hz => (hr z hz).trans (neg_le_neg (hfg z hz))⟩

lemma bound (hf : Certificate f d) (h : ∀ z : ℂ, z.re = 1/2 → c ≤ f z) :
    d+c ≤ 0 := by
  obtain ⟨P,a,hp,hA,hp0,hd,ha,hl,hr⟩ := hf.shift c
  refine ha.trans (boundary_deriv hp hA (fun z hz => add_nonpos (hl z hz) (hl _ hz))
    (fun z hz => (hr z hz).trans ?_) hp0 hd)
  exact neg_nonpos.mpr (sub_nonneg.mpr (h z hz))

end Certificate

end LogRank.PPT.Dual
