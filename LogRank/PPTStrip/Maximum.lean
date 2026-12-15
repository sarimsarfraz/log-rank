module
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! A boundary derivative test on the half strip. -/
@[expose] public section
noncomputable section
namespace LogRank.PPTStrip
open Finset Filter
open scoped Classical ComplexConjugate Topology

open Complex
variable {f : ℂ → ℂ}

def InStrip (z : ℂ) : Prop := 0 ≤ z.re ∧ z.re ≤ 1/2

/-- No uniformity across instances is needed. -/
def Bound (f : ℂ → ℂ) : Prop := ∃ M : ℝ, ∀ z, InStrip z → ‖f z‖ ≤ M

lemma reflect (hd : Differentiable ℂ f) :
    Differentiable ℂ (fun z => conj (f (conj z))) := by
  intro z
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨(continuous_conj.tendsto z).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun w hw => fun h => hw (Complex.conjCLE.injective h)⟩
  apply HasDerivAt.differentiableAt (f' := conj (deriv f (conj z)))
  rw [hasDerivAt_iff_tendsto_slope]
  have hu := (continuous_conj.tendsto _).comp ((hd (conj z)).hasDerivAt.tendsto_slope.comp ht)
  rw [show slope (fun z => conj (f (conj z))) z =
    (fun x => (conj (f (conj x)) - conj (f (conj z))) / (x-z)) from
    funext fun _ => slope_def_field _ _ _]
  simpa only [Function.comp_def,slope_def_field,map_div₀,map_sub,conj_conj] using hu

lemma maximum (hd : Differentiable ℂ f) (hb : ∃ M : ℝ, ∀ z, InStrip z → (f z).re ≤ M)
    (hl : ∀ z, z.re = 0 → (f z).re ≤ 0) (hr : ∀ z, z.re = 1/2 → (f z).re ≤ 0)
    {z : ℂ} (hz : InStrip z) : (f z).re ≤ 0 := by
  rw [← Real.exp_le_one_iff,← norm_exp]
  refine PhragmenLindelof.vertical_strip (f := fun x => exp (f x)) (a := 0) (b := 1/2) hd.cexp.diffContOnCl ?_
    (fun z h => by rw [norm_exp,Real.exp_le_one_iff]; exact hl z h)
    (fun z h => by rw [norm_exp,Real.exp_le_one_iff]; exact hr z h) hz.1 hz.2
  obtain ⟨M,hM⟩ := hb
  refine ⟨0,by positivity,M,?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨1,?_⟩
  rw [eventually_inf_principal]
  apply Eventually.of_forall
  intro x hx
  simp only [norm_exp,zero_mul,Real.exp_zero,mul_one,one_mul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact hM x ⟨hx.1.le,hx.2.le⟩

/-- Only the average of the real parts at conjugate boundary points matters. -/
lemma boundary_deriv (hd : Differentiable ℂ f)
    (hb : ∃ M : ℝ, ∀ z, InStrip z → (f z).re ≤ M)
    (hl : ∀ z : ℂ, z.re = 0 → (f z).re + (f (conj z)).re ≤ 0)
    (hr : ∀ z : ℂ, z.re = 1/2 → (f z).re + (f (conj z)).re ≤ 0)
    (hz : (f 0).re = 0) {d : ℂ} (hd₀ : HasDerivAt f d 0) : d.re ≤ 0 := by
  let h := fun z => f z + conj (f (conj z))
  have hm : ∀ {z}, InStrip z → (h z).re ≤ 0 := by
    intro z hstrip
    apply maximum (hd.add (reflect hd)) _ _ _ hstrip
    · obtain ⟨M,hM⟩ := hb
      refine ⟨M+M,fun w hw => ?_⟩
      rw [Pi.add_apply,add_re,conj_re]
      exact add_le_add (hM w hw) (hM (conj w) hw)
    · intro w hw
      simpa only [Pi.add_apply,add_re,conj_re] using hl w hw
    · intro w hw
      simpa only [Pi.add_apply,add_re,conj_re] using hr w hw
  have hd' : HasDerivAt f d ((0:ℝ) : ℂ) := by simpa
  apply le_of_tendsto hd'.real_of_complex.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht ht'
  have hh := hm (z := t) ⟨le_of_lt ht,le_of_lt ht'⟩
  simp only [h,add_re,conj_re,conj_ofReal] at hh
  rw [smul_eq_mul,zero_add,ofReal_zero,hz,sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht)) (by linarith)

end LogRank.PPTStrip
