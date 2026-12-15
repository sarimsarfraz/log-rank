module
public import LogRank.Composition.Budget
public import LogRank.Charts.Scale

/-! Converting the polynomial dimension and section estimates into communication cost. -/
@[expose] public section
noncomputable section
namespace LogRank.Composition
open GroupEntropy AltChart Layers LinearNormalizer Chief Charts Real
open scoped Classical Matrix

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
  {r : ℕ} {B : ℝ}

def cost (r : ℕ) := exp (10^23 * log (2*(r:ℝ))^(2/3:ℝ))

lemma rank_term (hr : 0 < r) :
    max (((L r)^40965)^218) (twoThirdsCost ((2*r)^40965 * (2*r)^40965)) ≤ cost r := by
  refine (Charts.cost 40965 hr le_rfl).trans (exp_le_exp.mpr ?_)
  have hc : Charts.constant 40965 ≤ 10^23 := by
    unfold Charts.constant
    norm_num
  have h : 0 ≤ log (2*(r:ℝ)) := by linarith only [TwoThirds.half_le_log hr]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

lemma transfer (hr : 0 < r) :
    max ((budget r B)^218) (twoThirdsCost ((2*r)^40965 * (2*r)^40965)) ≤
      max (B^5668) (cost r) := by
  have hL : 0 ≤ (L r)^40965 := zero_le_one.trans (one_le_pow₀ (one hr))
  rw [budget,max_pow_of_nonneg (by positivity) hL,← pow_mul,max_assoc]
  exact max_le_max le_rfl (rank_term hr)

lemma transfer_small (hr : 0 < r) :
    max ((budget r ((L r)^40))^218) (twoThirdsCost ((2*r)^40965 * (2*r)^40965)) ≤
      cost r := by
  unfold budget
  rw [← pow_mul,max_eq_right (pow_le_pow_right₀ (one hr) (by decide : 40*26 ≤ 40965))]
  exact rank_term hr

end LogRank.Composition
