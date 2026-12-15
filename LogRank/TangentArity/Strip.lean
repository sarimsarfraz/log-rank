module
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A scalar interpolation inequality for entire functions bounded on the unit strip. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Complex.HadamardThreeLines Real Finset Filter Set
open scoped Topology

structure Strip (f : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ f
  bounded : ∃ B : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ‖f z‖ ≤ B

namespace Strip

variable {f g : ℂ → ℂ}

lemma const (c : ℂ) : Strip (fun _ => c) :=
  ⟨differentiable_const _,‖c‖,fun _ _ => le_rfl⟩

lemma add (hf : Strip f) (hg : Strip g) : Strip (fun z => f z + g z) := by
  obtain ⟨A,hA⟩ := hf.bounded
  obtain ⟨B,hB⟩ := hg.bounded
  exact ⟨hf.diff.add hg.diff, A+B,fun z hz =>
    (norm_add_le _ _).trans (add_le_add (hA z hz) (hB z hz))⟩

lemma mul (hf : Strip f) (hg : Strip g) : Strip (fun z => f z * g z) := by
  obtain ⟨A,hA⟩ := hf.bounded
  obtain ⟨B,hB⟩ := hg.bounded
  exact ⟨hf.diff.mul hg.diff,A*B,fun z hz => (norm_mul _ _).le.trans
    (mul_le_mul (hA z hz) (hB z hz) (norm_nonneg _) ((norm_nonneg _).trans (hA z hz)))⟩

lemma sum {I : Type} (v : I → ℂ → ℂ) (h : ∀ i, Strip (v i)) (s : Finset I) :
    Strip (fun z => ∑ i ∈ s, v i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0:ℂ)
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih

lemma prod {I : Type} (v : I → ℂ → ℂ) (h : ∀ i, Strip (v i)) (s : Finset I) :
    Strip (fun z => ∏ i ∈ s, v i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (1:ℂ)
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a).mul ih

lemma exp_line (c : ℝ) : Strip (fun z => Complex.exp (z * c)) := by
  refine ⟨(differentiable_id.mul (differentiable_const _)).cexp,exp |c|,?_⟩
  intro z hz
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,exp_le_exp]
  change z.re ∈ Icc (0:ℝ) 1 at hz
  exact (mul_le_mul_of_nonneg_left (le_abs_self c) hz.1).trans
    (mul_le_of_le_one_left (abs_nonneg c) hz.2)

theorem derivative_bound (hf : Strip f) {d : ℂ} {R : ℝ} (hd : HasDerivAt f d 0)
    (hz : f 0 = 1)
    (h₀ : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ 1)
    (h₁ : ∀ z : ℂ, z.re = 1 → ‖f z‖ ≤ exp R) :
    d.re ≤ R := by
  have hB : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    obtain ⟨B,hB⟩ := hf.bounded
    exact ⟨B,fun _ ⟨z,hz,he⟩ => he ▸ hB z hz⟩
  have hL : HasDerivAt (fun x : ℝ => (f x).re) d.re 0 :=
    HasDerivAt.real_of_complex (by simpa only [Complex.ofReal_zero] using hd)
  have hR : HasDerivAt (fun x : ℝ => exp (R*x)) R 0 := by
    simpa only [id_eq,mul_zero,exp_zero,one_mul,mul_one] using
      ((hasDerivAt_id' (0:ℝ)).const_mul R).exp
  apply le_of_tendsto_of_tendsto hL.tendsto_slope_zero_right hR.tendsto_slope_zero_right
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hp, (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with t ht ht'
  have ht₁ : (t:ℂ) ∈ verticalClosedStrip 0 1 := by
    exact ⟨ht.le,ht'.le⟩
  have hb := norm_le_interp_of_mem_verticalClosedStrip₀₁' f ht₁ hf.diff.diffContOnCl
    hB (a := 1) (b := exp R) h₀ h₁
  simp only [Complex.ofReal_re,one_rpow,one_mul,← exp_mul] at hb
  simp only [zero_add,Complex.ofReal_zero,hz,Complex.one_re,mul_zero,exp_zero,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub ((Complex.re_le_norm _).trans hb) le_rfl)
    (by positivity)

end Strip
end LogRank.TangentArity

