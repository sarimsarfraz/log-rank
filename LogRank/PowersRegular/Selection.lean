module

public import LogRank.PowersRegular.Spectrum
public import LogRank.PowersRegular.Moments

/-!
# Independent rows of bounded leverage
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
variable {a : X → ι → ℝ} {p₀ p q : Law X} {T F : Mat ι} {η β K : ℝ}

/-- A set of probability at least one half carries appreciable
reference mass if relative entropy is bounded. -/
theorem original_mass {B : ℝ} (hb : 1 ≤ B) (hp : p.AC p₀) (hk : p.KL p₀ ≤ 42*B)
    (S : X → Prop) (hs : 1/2 ≤ p.prob S) : exp (-100*B) ≤ p₀.prob S := by
  let f (x : X) := if S x then 100*B else 0
  have hf : p.E f = 100*B * p.prob S := by
    rw [prob_E,← E_mul_left]
    exact p.E_congr fun x _ => by by_cases h : S x <;> simp [f,h]
  by_contra! hh
  have hh₁ : p₀.prob S * exp (100*B) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hh.le (exp_pos (100*B)).le
    rwa [← exp_add,neg_mul,neg_add_cancel,exp_zero] at h
  have hz : Z p₀ f ≤ 2 := by
    refine le_trans (b := p₀.prob S * exp (100*B) + 1) ?_ (by linarith only [hh₁])
    rw [prob_E,← E_mul_right,← p₀.E_const 1,← E_add]
    refine p₀.E_mono fun x _ => ?_
    by_cases h : S x <;> simp [f,h]
  have h := KL_nonneg (hp.trans (AC_tilt p₀ f))
  rw [KL_tilt _ _ hp,hf] at h
  linarith only [h,hk,hz,log_le_sub_one_of_pos (Zpos p₀ f),hb,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ B by linarith only [hb])]

lemma Optimal.KL_le (hop : Optimal p₀ p a (jitter (Fintype.card ι)) (K / Fintype.card ι))
    (hR : 16 ≤ (Fintype.card ι:ℝ)) (hk : 1 ≤ K) (ha : Ternary a) :
    p.KL p₀ ≤ 42*(K*log (Fintype.card ι:ℝ)) := by
  have hp : 0 < (Fintype.card ι:ℝ) := by linarith only [hR]
  have ht := hop.value p₀ (AC.refl _)
  rw [show p₀.KL p₀ = 0 by simp only [KL,sub_self,E_const],zero_add] at ht
  have h₁ : 0 ≤ K / Fintype.card ι := div_nonneg (by linarith only [hk]) hp.le
  have hu := sub_le_self (gain a p₀ (jitter (Fintype.card ι)))
    (gain_nonneg a p (jitter_pos hp))
  have hl := mul_le_mul_of_nonneg_left (hu.trans (ha.gain_le p₀ hR)) h₁
  unfold gain at hl
  have he : K/(Fintype.card ι:ℝ) * (Fintype.card ι * (42*log (Fintype.card ι:ℝ))) =
      42 * (K*log (Fintype.card ι:ℝ)) := by field_simp
  linarith only [ht,hl,he]

lemma White.bounded_half (hT : White T a p η) (hη : 0 < η) (hr : 0 < (Fintype.card ι:ℝ)) :
    1/2 ≤ p.prob (fun x => score T a 1 x ≤ 2 * Fintype.card ι) := by
  have hh := Stretched.prob_markov p (fun x => quad_nonneg
    (F := (1:Mat ι)) PosSemidef.one (T *ᵥ a x))
    (fun x => ¬ score T a 1 x ≤ 2 * Fintype.card ι) (t := 2 * (Fintype.card ι:ℝ))
    fun _ _ hx => (not_le.mp hx).le
  have hu := hT.iso hη (F := (1:Mat ι)) PosSemidef.one
  rw [trace_one] at hu
  have hm := hh.trans hu
  rw [Stretched.prob_not] at hm
  apply le_of_mul_le_mul_left _ hr
  linarith only [hm]

theorem Optimal.independent
    (hop : Optimal p₀ p a (jitter (Fintype.card ι)) (K / Fintype.card ι))
    (hT : White T a p (jitter (Fintype.card ι)))
    (hR : 16 ≤ (Fintype.card ι:ℝ)) (hk : 1 ≤ K) (ha : Ternary a) (hs : Spread p₀ a K) :
    ∃ U : Finset X, Fintype.card ι < 2*U.card ∧ LinearIndependent ℝ (fun x : U => a x) ∧
      ∀ x ∈ U, score T a 1 x ≤ 2 * Fintype.card ι := by
  let S := univ.filter fun x => score T a 1 x ≤ 2*Fintype.card ι
  have h : 0 < (Fintype.card ι:ℝ) := by linarith only [hR]
  have hh : 1/2 ≤ p.prob (· ∈ S) := by
    simpa only [S,mem_filter,mem_univ,true_and] using hT.bounded_half (jitter_pos h) h
  have hm := original_mass (one_le_mul_of_one_le_of_one_le hk (log_large hR))
    hop.ac (hop.KL_le hR hk ha) _ hh
  rw [← mul_assoc] at hm
  obtain ⟨U,hu,hc,hi⟩ := hs S hm
  exact ⟨U,hc,hi,fun _ hx => (mem_filter.mp (hu hx)).2⟩

end LogRank.PowersRegular
