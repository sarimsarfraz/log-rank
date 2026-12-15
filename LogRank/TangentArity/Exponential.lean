module
public import LogRank.TangentArity.Strip
public import LogRank.ScaleTransfer.Operators

/-! Differentiating a change of weight on a finite family of scalar observables. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix

variable {I : Type} [Fintype I]

def shifted (w θ : I → ℝ) (g : I → ℂ → ℂ) (z : ℂ) :=
  ∑ i, (w i:ℂ) * Complex.exp (z * θ i) * g i z

def unshifted (w : I → ℝ) (g : I → ℂ → ℂ) (z : ℂ) :=
  ∑ i, (w i:ℂ) * g i z

lemma shifted_regular (w θ : I → ℝ) (g : I → ℂ → ℂ) (hg : ∀ i, Strip (g i)) :
    Strip (shifted w θ g) :=
  Strip.sum _ (fun i => ((Strip.const (w i)).mul (Strip.exp_line (θ i))).mul (hg i)) univ

lemma shifted_zero (w θ : I → ℝ) (g : I → ℂ → ℂ) :
    shifted w θ g 0 = unshifted w g 0 := by
  simp only [shifted,zero_mul,Complex.exp_zero,mul_one,unshifted]

lemma shifted_derivative (w θ : I → ℝ) (g : I → ℂ → ℂ) (hg : ∀ i, Strip (g i))
    {d : ℂ} (h : HasDerivAt (unshifted w g) d 0) :
    HasDerivAt (shifted w θ g) (d + ∑ i, (w i:ℂ)*θ i*g i 0) 0 := by
  let f (i : I) (z : ℂ) := (w i:ℂ) * (Complex.exp (z * θ i) - 1) * g i z
  have hs (i : I) : HasDerivAt (f i) ((w i:ℂ)*θ i*g i 0) 0 := by
    have hh := (((((hasDerivAt_id' (0:ℂ)).mul_const (θ i:ℂ)).cexp).sub_const (1:ℂ)).const_mul
      (w i:ℂ)).mul ((hg i).diff 0).hasDerivAt
    simp only [zero_mul,Complex.exp_zero,sub_self,one_mul,mul_zero,add_zero] at hh
    exact hh
  have he : shifted w θ g = fun z => unshifted w g z + ∑ i, f i z := by
    funext z
    rw [shifted,unshifted,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold f
    ring
  rw [he]
  exact h.add (HasDerivAt.fun_sum fun i _ => hs i)

lemma shifted_cauchy (r o θ : I → ℝ) (g : I → ℂ → ℂ)
    (hn : ∀ i, 0 ≤ r i) (hs : ∑ i, r i * (o i)^2 = 1)
    {z : ℂ} {b : I → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hw : ∀ i, 0 < r i → o i ≠ 0 → r i * exp (2*z.re*θ i) ≤ b i) :
    ‖shifted (fun i => r i*o i) θ g z‖^2 ≤ ∑ i, b i * ‖g i z‖^2 := by
  let u (i : I) := √(r i) * |o i|
  let v (i : I) := √(b i) * ‖g i z‖
  have hu : ∑ i, u i ^ 2 = 1 := by
    simp only [u,mul_pow,sq_abs,sq_sqrt (hn _),hs]
  have hv : ∑ i, v i ^ 2 = ∑ i, b i * ‖g i z‖^2 := by
    simp only [v,mul_pow,sq_sqrt (hb _)]
  have hm : ‖shifted (fun i => r i*o i) θ g z‖ ≤ ∑ i, u i * v i := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg (hn _)]
    unfold u v
    rcases (hn i).eq_or_lt with h|h
    · simp [← h]
    by_cases ho : o i = 0
    · simp [ho]
    have h₁ : √(r i) * exp (z.re * θ i) ≤ √(b i) := by
      apply le_sqrt_of_sq_le
      rw [mul_pow,sq_sqrt h.le,sq,← exp_add,show z.re*θ i+z.re*θ i=2*z.re*θ i by ring]
      exact hw _ h ho
    have h₂ := mul_le_mul_of_nonneg_left h₁
      (by positivity : 0 ≤ √(r i) * |o i| * ‖g i z‖)
    linarith only [h₂,congrArg (fun y : ℝ => y * |o i| * exp (z.re*θ i)*‖g i z‖)
      (sq_sqrt h.le)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans ?_
  rw [← hv,← one_mul (∑ i, v i ^ 2),← hu]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

end LogRank.TangentArity

