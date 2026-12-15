module

public import LogRank.PowersRegular.Stationary
public import LogRank.Stretched.Events

/-!
# Finite exponential moments of contracted quadratic forms
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
variable {a : X → ι → ℝ} {p₀ p q : Law X} {T F : Mat ι} {η β K : ℝ}

def Moments (p : Law X) (K : ℝ) (f : X → ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ 1/2 →
    p.E (fun x => exp (K*t*(f x - p.E f))) ≤ exp (2*K*t^2)

def statistic (T : Mat ι) (a : X → ι → ℝ) (F : Mat ι) (x : X) : ℝ :=
  score T a F x / Fintype.card ι

omit [DecidableEq ι] in
lemma mean_statistic (p : Law X) (T : Mat ι) (a : X → ι → ℝ) (F : Mat ι) :
    p.E (statistic T a F) = p.E (score T a F) / Fintype.card ι := by
  unfold statistic
  simp only [div_eq_mul_inv,E_mul_right]

/-- Apply the variational bound to the exponential tilt of a single test. -/
theorem Optimal.moments (hop : Optimal p₀ p a η (K / Fintype.card ι)) (hη : 0 < η)
    (hK : 0 < K) (hR : 0 < (Fintype.card ι:ℝ)) (hT : White T a p η) (hF : Contractive F) :
    Moments p K (statistic T a F) := by
  intro t ht
  let f := statistic T a F
  let g (x : X) := K*t*(f x - p.E f)
  let q := tilt p g
  have he : q.E g = K*t*(q.E f - p.E f) := by unfold g; rw [E_mul_left,E_sub,E_const]
  have hh := hop.compare hη (div_pos hK hR) hT hF ht (tilt_AC p g)
  have hq : q.KL p = q.E g - log (Z p g) := tilt_KL p g
  rw [hq,he] at hh
  unfold f at hh
  rw [mean_statistic,mean_statistic] at hh
  change Z p g ≤ _
  rw [← log_le_iff_le_exp (Zpos _ _)]
  field_simp at hh
  apply le_of_mul_le_mul_left _ hR
  linarith only [hh]

namespace Moments

variable {f : X → ℝ} (hf : Moments p K f)
include hf

theorem abs_moment {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    p.E (fun x => exp (K*t*|f x - p.E f|)) ≤ 2*exp (2*K*t^2) := by
  have h₁ := hf t (by rwa [abs_of_nonneg ht])
  have h₂ := hf (-t) (by rwa [abs_neg,abs_of_nonneg ht])
  rw [neg_sq] at h₂
  rw [two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← E_add]
  refine p.E_mono fun x _ => ?_
  rcases le_total 0 (f x - p.E f) with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos h,mul_neg,mul_neg,neg_mul]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem mean_abs (hK : 1 ≤ K) :
    √K * p.E (fun x => |f x - p.E f|) ≤ 8 := by
  have hK₀ := zero_lt_one.trans_le hK
  have hs : 1 ≤ √K := one_le_sqrt.mpr hK
  let t := 1/(2*√K)
  have ht : t ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hs])
  have h := hf.abs_moment (show 0 ≤ t by unfold t; positivity) ht
  have h₁ : 2*K*t^2 = 1/2 := by unfold t; field_simp; rw [sq_sqrt hK₀.le]
  have h₂ : K*t = √K/2 := by unfold t; field_simp; rw [sq_sqrt hK₀.le]
  have he : exp (1/2) ≤ 2 := by
    apply le_of_mul_le_mul_right _ (exp_pos (-(1/2)))
    rw [← exp_add,add_neg_cancel,exp_zero]
    linarith only [add_one_le_exp (-(1/2))]
  rw [h₁,h₂] at h
  have hm : √K/2 * p.E (fun x => |f x - p.E f|) ≤
      p.E (fun x => exp (√K / 2 * |f x - p.E f|)) := by
    rw [← E_mul_left]
    exact p.E_mono fun x _ => by linarith only [add_one_le_exp (√K / 2 * |f x - p.E f|)]
  linarith only [hm,h,he]

theorem tail (hK : 0 < K) {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 2) :
    p.prob (fun x => h < |f x - p.E f|) ≤ 2*exp (-K*h^2/8) := by
  have hm := hf.abs_moment (show 0 ≤ h/4 by linarith) (by linarith only [hh'])
  have hh₁ := Stretched.prob_markov p (fun x => (exp_pos (K*(h/4)*|f x - p.E f|)).le)
    (fun x => h < |f x - p.E f|) (t := exp (K*(h/4)*h))
    fun x _ hx => exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le (by positivity))
  refine le_of_mul_le_mul_left ((hh₁.trans hm).trans_eq ?_) (exp_pos _)
  rw [mul_left_comm,← exp_add]
  congr 2
  ring

end Moments

end LogRank.PowersRegular
