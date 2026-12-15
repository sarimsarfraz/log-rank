module
public import LogRank.DyadicMoments.Main
public import LogRank.DyadicCND.Main

/-! Crossed-kernel positivity and comparison force exact constancy at the square-root scale. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Moments
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park.Many

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {r : ℕ} {L : ℝ} {f : G → Bool} {w : Law (freq f)}

lemma half_budget (hr : 2 ≤ r) : 340 * log (2*(r:ℝ)) ≤ threshold r := by
  have h₀ : 0 ≤ log (2*(r:ℝ)) := by linarith [log_two_le r (by omega)]
  let t := √(672*log (2*(r:ℝ)))
  have ht : 0 ≤ t := sqrt_nonneg _
  have hs : t^2 = 672*log (2*(r:ℝ)) := Real.sq_sqrt (by positivity)
  have h := quadratic_le_exp_of_nonneg ht
  change _ ≤ 1000*exp t
  linarith only [h,hs,ht,h₀]

lemma gap {B x : ℝ} (hL : 1000 ≤ L) (hB : B ≤ L)
    (hx : 0 ≤ x) (h : 1-x^2 ≤ 28*B/L^4) : 1/2 < x := by
  have hp : 0 < L := by linarith
  have hh : 28*B/L^4 ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    refine (show 28*B*2 ≤ L^2 by
      linarith only [hB,hp,mul_le_mul_of_nonneg_right hL hp.le]).trans ?_
    exact pow_le_pow_right₀ (by linarith) (by decide)
  by_contra! h'
  nlinarith only [h.trans hh,mul_le_mul h' h' hx (by norm_num)]

theorem tests_constant (hG : ∀ x : G, x+x=0) (hr : 2 ≤ r)
    (hs : sparsity f ≤ r) (hL : 1000 ≤ L) (hl : 340*log (2*(r:ℝ)) ≤ L)
    (hb : 672*log (2*(r:ℝ)) ≤ log L^2)
    (hm : Minimum (spectrum f) w (scales L) ⌈L^16⌉₊ (1/L^10))
    (hreg : Regular (spectrum f) w (scales L) ⌈L^16⌉₊ L)
    (hk : KernelPositive (spectrum f) w (scales L))
    (hsw : SplitSandwich (spectrum f) w (scales L)) :
    ∀ x, f x = f 0 := by
  have hp : 0 < L := by linarith
  have h₁ : 1 ≤ L := by linarith
  have hr' : log (2*(r:ℝ)) ≤ L := by linarith only [hl,hL]
  have e := signed_estimates hG hr hs hL hr' hm hreg
  have h := signed_obstruction_scale hG hm hr hs hL hr' (top_le h₁) (scales_pos L)
    (time_bounds h₁).1 (budget_pos r L) e.supported hk hsw
  apply constant hG hr hs hL hr' hm hreg
  refine lt_of_le_of_lt ?_ (gap hL (budget_le hL hb) (one_div_nonneg.mpr (Z_pos _ _ _).le) h)
  rw [div_le_div_iff₀ hp (by norm_num)]
  linarith only [hl]

theorem negative_constant (hG : ∀ x : G, x+x=0) (hr : 2 ≤ r)
    (hs : sparsity f ≤ r) (hL : 1000 ≤ L) (hl : 340*log (2*(r:ℝ)) ≤ L)
    (hb : 672*log (2*(r:ℝ)) ≤ log L^2)
    (hm : Minimum (spectrum f) w (scales L) ⌈L^16⌉₊ (1/L^10))
    (hreg : Regular (spectrum f) w (scales L) ⌈L^16⌉₊ L)
    (hd : NegativeType (price w (scales L))) : ∀ x, f x = f 0 := by
  obtain ⟨hk,hsw⟩ := hd.tests (freq_binary hG f) (spectrum f)
  exact tests_constant hG hr hs hL hl hb hm hreg hk hsw

end LogRank.Dyadic.Moments
