module
public import LogRank.TangentArity.SplitEntropy
public import LogRank.TangentArity.SpectralMean

/-! Drift and the centered error in a coupled increment. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω I : Type} [Fintype Ω] [Fintype I]

structure Site (Ω : Type) [Fintype Ω] where
  u : Law Ω
  v : Ω → ℂ
  full : ∀ x, 0 < u x
  unit : ∀ x, ‖v x‖ = 1
  center : meanC u v = 0
  mgf : ∀ z : ℂ, u.E (fun x => exp (2*(z * v x).re)) ≤ exp (‖z‖^2)

lemma meanC_re (p : Law Ω) (f : Ω → ℂ) :
    (meanC p f).re = p.E (fun x => (f x).re) := by
  simp only [meanC,Complex.re_sum,Complex.re_ofReal_mul,E]

lemma meanC_mult (p : Law Ω) (f : Ω → ℂ) (c : ℂ) :
    p.E (fun x => (f x * c).re) = (meanC p f * c).re := by
  rw [← meanC_re]
  simp only [meanC,sum_mul,mul_assoc]

lemma meanC_sub (p : Law Ω) (f g : Ω → ℂ) :
    meanC p (fun x => f x - g x) = meanC p f - meanC p g := by
  simp only [meanC,mul_sub,sum_sub_distrib]

lemma meanC_const (p : Law Ω) (c : ℂ) : meanC p (fun _ => c) = c := by
  simp only [meanC,← sum_mul,← Complex.ofReal_sum,p.total,Complex.ofReal_one,one_mul]

lemma Site.drift (s : Site Ω) (p : Law Ω) :
    ‖meanC p s.v‖^2 ≤ p.KL s.u := by
  let z := star (meanC p s.v)
  let f (x : Ω) := 2*(s.v x * z).re
  have ht : s.u.E (fun x => exp (f x)) ≤ exp (‖meanC p s.v‖^2) := by
    have h := s.mgf z
    rw [show ‖z‖ = _ from norm_star _] at h
    unfold f
    simp_rw [mul_comm (s.v _) z]
    exact h
  have hs (x) : 0 < s.u x * exp (f x) := mul_pos (s.full _) (exp_pos _)
  have hh := p.log_sum (fun x => s.u x * exp (f x)) (fun x => (hs x).le) (fun x _ => hs x)
  have hp : 0 < s.u.E (fun x => exp (f x)) := by
    obtain ⟨x,hx⟩ := s.u.exists_pos
    exact s.u.E_single_pos (fun _ => (exp_pos _).le) hx (exp_pos _)
  have he := hh.trans (log_le_log hp ht)
  simp only [log_mul (s.full _).ne' (exp_pos _).ne',log_exp,E_sub,E_add] at he
  have hf : p.E f = 2*‖meanC p s.v‖^2 := by
    unfold f z
    rw [E_mul_left,meanC_mult,Complex.star_def,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  rw [hf] at he
  rw [KL,E_sub]
  linarith only [he]

lemma zero_error (p : Law Ω) (f : Ω → ℂ) (hf : meanC p f = 0) (a b : I → ℂ) :
    p.E (fun x => cnorm (a + f x • b)^2) = cnorm a^2 +
      p.E (fun x => ‖f x‖^2) * cnorm b^2 := by
  simp_rw [add_comm a,cnorm_add_sq,cnorm_smul,mul_pow,smul_dotProduct,smul_eq_mul]
  rw [E_add,E_add,E_const,E_mul_right,E_mul_left,meanC_mult,hf]
  simp only [zero_mul,Complex.zero_re,mul_zero,zero_add,add_comm]

lemma remove_mean (p : Law Ω) (f : Ω → ℂ) :
    p.E (fun x => ‖f x - meanC p f‖^2) ≤ p.E (fun x => ‖f x‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_sub]
  rw [E_sub,E_add,E_const,E_mul_left,meanC_mult,Complex.mul_conj,Complex.ofReal_re]
  linarith only [Complex.normSq_nonneg (meanC p f)]

lemma Coupled.mean {p q : Law Ω} {w : Law (Ω × Ω)} (h : Coupled p q w) (v : Ω → ℂ) :
    meanC w (fun x => v x.1 - v x.2) = meanC p v - meanC q v := by
  apply Complex.ext
  · simp only [Complex.sub_re,meanC_re,E_sub,h.left (fun x => (v x).re),
      h.right (fun x => (v x).re)]
  · have he {A : Type} [Fintype A] (p : Law A) (v : A → ℂ) :
        (meanC p v).im = p.E (fun x => (v x).im) := by
      simp only [meanC,Complex.im_sum,Complex.im_ofReal_mul,E]
    simp only [Complex.sub_im,he,E_sub,h.left (fun x => (v x).im),
      h.right (fun x => (v x).im)]




lemma Coupled.energy {p : Law Ω} (s : Site Ω) {w : Law (Ω × Ω)} (h : Coupled p s.u w)
    (a b : I → ℂ) :
    w.E (fun x => cnorm (a + (s.v x.1 - s.v x.2 - meanC p s.v) • b)^2) ≤
      cnorm a^2 + 8*√(p.KL s.u)*cnorm b^2 := by
  let f (x : Ω × Ω) := s.v x.1 - s.v x.2
  have he : meanC w f = meanC p s.v := by
    unfold f
    rw [h.mean,s.center,sub_zero]
  have hz : meanC w (fun x => f x - meanC p s.v) = 0 := by
    rw [meanC_sub,meanC_const,he,sub_self]
  rw [zero_error w _ hz]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [← he]
  refine (remove_mean w f).trans ?_
  have hv : w.E (fun x => ‖f x‖^2) ≤ 4*w.prob (fun x => x.1 ≠ x.2) := by
    rw [prob_E,← E_mul_left]
    refine E_mono _ fun x _ => ?_
    unfold f
    split
    · have hu := norm_sub_le (s.v x.1) (s.v x.2)
      rw [s.unit,s.unit] at hu
      nlinarith only [hu,norm_nonneg (s.v x.1 - s.v x.2)]
    · next h =>
      rw [not_ne_iff.mp h,sub_self,norm_zero]
      norm_num
  linarith only [hv,h.mismatch (fun x _ => s.full x)]

lemma energy_bound {x ε τ : ℝ} (hx : 0 ≤ x) (he : 0 < ε) :
    8*√x*τ ≤ ε^2*x + 16/ε^2*τ^2 := by
  have h := sq_nonneg (ε*√x - 4/ε*τ)
  rw [sub_sq,mul_pow,sq_sqrt hx,mul_pow,div_pow] at h
  have hh : 2 * (ε*√x) * (4/ε*τ) = 8*√x*τ := by field_simp; ring
  rw [hh] at h
  linarith only [h]

end LogRank.TangentArity.Transport

