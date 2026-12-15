module

public import LogRank.PowersRegular.Moments

/-!
# Renormalizing a random denominator
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X : Type} [Fintype X] {p : Law X} {f g : X → ℝ} {K : ℝ}

def keep (g : X → ℝ) (x : X) := 1/3 ≤ g x

lemma retained (hK : 10^12 ≤ K) (hg : Moments p K g) (hl : 2/5 ≤ p.E g) :
    3/4 ≤ p.prob (keep g) := by
  have hv := hg.mean_abs (by linarith only [hK])
  have hs : 10^6 ≤ √K :=
    (le_sqrt (by norm_num) (by linarith only [hK])).mpr (by linarith only [hK])
  have hh := Stretched.prob_markov p (fun x => abs_nonneg (g x - p.E g))
    (fun x => ¬ keep g x) (t := 1/15) fun x _ hx => by
      unfold keep at hx
      linarith only [hl,not_le.mp hx,neg_le_abs (g x - p.E g)]
  rw [Stretched.prob_not] at hh
  have hm := mul_le_mul_of_nonneg_right hs (p.E_nonneg fun x => abs_nonneg (g x - p.E g))
  linarith only [hh,hv,hm]

lemma retained_mean (hp : 3/4 ≤ p.prob (keep g)) (hf : ∀ x, 0 ≤ f x) :
    (p.condition (keep g)).E f ≤ (4/3) * p.E f := by
  have hp' : 0 < p.prob (keep g) := by linarith only [hp]
  rw [E_condition _ _ hp',div_le_iff₀ hp']
  refine (p.E_mono (g := f) fun x _ => ?_).trans ?_
  · split
    · exact le_rfl
    exact hf _
  linarith only [mul_le_mul_of_nonneg_left hp (p.E_nonneg hf)]

lemma ratio_error {a b u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (huv : u ≤ v)
    (hb : 1/3 ≤ b) : |a/b - u/v| ≤ 3 * (|a-u| + |b-v|) := by
  have hc : 0 ≤ u/v := div_nonneg hu hv.le
  have hd : u/v ≤ 1 := (div_le_one hv).mpr huv
  have hb' : 0 < b := by linarith only [hb]
  have he : a/b - u/v = ((a-u) - u/v * (b-v)) / b := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hb',div_le_iff₀ hb']
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hc]
  linarith only [mul_le_mul_of_nonneg_right hd (abs_nonneg (b-v)),
    mul_le_mul_of_nonneg_left hb (add_nonneg (abs_nonneg (a-u)) (abs_nonneg (b-v)))]

lemma ratio_mean (hK : 10^12 ≤ K) (hf : Moments p K f) (hg : Moments p K g)
    (hl : 2/5 ≤ p.E g) (hn : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ g x) :
    √K * (p.E f / p.E g - (p.condition (keep g)).E (fun x => f x/g x)) ≤ 64 := by
  let μ := p.condition (keep g)
  have h₀ := retained hK hg hl
  have hp : 0 < p.prob (keep g) := by linarith only [h₀]
  have he : p.E f / p.E g - μ.E (fun x => f x/g x) ≤
      3 * (μ.E (fun x => |f x-p.E f|) + μ.E (fun x => |g x-p.E g|)) := by
    rw [← μ.E_const (p.E f / p.E g),← E_sub,← E_add,← E_mul_left]
    refine μ.E_mono fun x hx => ?_
    have hk := ((condition_pos_iff _ _ hp x).mp hx).2
    refine (le_abs_self _).trans ?_
    rw [abs_sub_comm]
    exact ratio_error (p.E_nonneg hn) (by linarith only [hl]) (p.E_mono fun x _ => hu x) hk
  have h₁ := retained_mean h₀ (fun x => abs_nonneg (f x - p.E f))
  have h₂ := retained_mean h₀ (fun x => abs_nonneg (g x - p.E g))
  have hm := he.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num))
  have hk : 1 ≤ K := by linarith only [hK]
  refine (mul_le_mul_of_nonneg_left hm (sqrt_nonneg K)).trans ?_
  linarith only [hf.mean_abs hk,hg.mean_abs hk]

theorem ratio_cap (hK : 10^12 ≤ K) (hf : Moments p K f) (hg : Moments p K g)
    (hl : 2/5 ≤ p.E g) (hn : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ g x)
    {h : ℝ} (hh : 0 < h) :
    (p.condition (keep g)).prob (fun x =>
      (p.condition (keep g)).E (fun y => f y / g y) + h < f x / g x) ≤
        100 * exp (-(10^8)⁻¹ * K * h^2) := by
  let μ := p.condition (keep g)
  let A (x) := μ.E (fun y => f y / g y) + h < f x / g x
  have hp := retained hK hg hl
  have hk : 0 < K := by linarith only [hK]
  have hs := sqrt_pos.mpr hk
  change μ.prob A ≤ _
  by_cases ht : √K * h ≤ 128
  · refine (μ.prob_le_one _).trans ?_
    have hh' := pow_le_pow_left₀ (show 0 ≤ √K * h by positivity) ht 2
    rw [mul_pow,sq_sqrt hk.le] at hh'
    linarith only [hh',add_one_le_exp (-(10^8)⁻¹ * K * h^2)]
  by_cases h₁ : 1 ≤ h
  · refine le_trans (b := 0) ?_ (by positivity)
    have hz : 0 ≤ μ.E (fun y => f y / g y) := μ.E_nonneg fun y =>
      div_nonneg (hn y) ((hn y).trans (hu y))
    rw [prob_E]
    refine μ.E_le_of_forall_le fun x hx => ?_
    rw [ite_eq_right]
    intro he
    have hv : 1/3 ≤ g x := ((condition_pos_iff p _ (by linarith only [hp]) x).mp hx).2
    have hm := (div_le_one (show 0 < g x by linarith only [hv])).mpr (hu x)
    unfold A at he
    linarith only [he,hz,hm,h₁]
  have hd : p.E f / p.E g - μ.E (fun x => f x/g x) ≤ h/2 := by
    apply le_of_mul_le_mul_left _ hs
    exact (ratio_mean hK hf hg hl hn hu).trans (by linarith only [not_le.mp ht])
  let U (x) := h/12 < |f x - p.E f|
  let V (x) := h/12 < |g x - p.E g|
  have hm : p.prob (keep g) * μ.prob A ≤ p.prob U + p.prob V := by
    rw [show μ = p.condition (keep g) from rfl,Stretched.prob_cond_mul]
    refine (p.prob_mono ?_).trans (Stretched.prob_or _ _ _)
    intro x hx
    have he := ratio_error (a := f x) (p.E_nonneg hn) (by linarith only [hl] : 0 < p.E g)
      (p.E_mono fun y _ => hu y) hx.1
    have ha := hx.2
    unfold A at ha
    unfold U V
    by_contra! hh'
    linarith only [he,ha,hd,hh'.1,hh'.2,le_abs_self (f x/g x - p.E f/p.E g)]
  have hh₀ : 0 ≤ h/12 := by positivity
  have hh₂ : h/12 ≤ 2 := by linarith only [not_le.mp h₁]
  have he := hm.trans (add_le_add (hf.tail hk hh₀ hh₂) (hg.tail hk hh₀ hh₂))
  have hex : exp (-K*(h/12)^2/8) ≤ exp (-(10^8)⁻¹*K*h^2) := by
    rw [exp_le_exp]
    linarith only [show 0 ≤ K*h^2 by positivity]
  linarith only [he,hex,mul_le_mul_of_nonneg_right hp (μ.prob_nn A),
    exp_pos (-(10^8)⁻¹*K*h^2)]

end LogRank.PowersRegular
