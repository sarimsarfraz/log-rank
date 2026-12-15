module
public import LogRank.BalanceBook.Residual
public import LogRank.Balance.Factor

/-! Costs of all deletions before and after changing the law. -/
@[expose] public section
noncomputable section
namespace LogRank.BalanceBook
open Entropy Entropy.Law MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace

variable {I G : Type} [Fintype G] [Nonempty G]
open MarkedRows
open Stretched (absorb_exp)

variable {M : Type} [Fintype M] {p μ : Law M} {d D n : ℕ} {K L : ℝ}

omit [Fintype G] [Nonempty G] in
theorem pair_price (h : Balance.Close p μ L) (E : M × M → Prop) :
    (μ.pair μ).prob E ≤ exp (2*L) * (p.pair p).prob E := by
  rw [prob,prob,mul_sum,two_mul,exp_add]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : E z
  · rw [ite_eq_left hz,ite_eq_left hz,pair_apply,pair_apply,mul_mul_mul_comm]
    exact mul_le_mul (h.2 _) (h.2 _) (μ.nn _) (mul_nonneg (exp_pos _).le (p.nn _))
  simp [hz]

omit [Fintype G] [Nonempty G] in
theorem costs (h : Scale d D n K L) :
    3*K^(-(1/100:ℝ)) + (K^400)⁻¹ ≤ exp (-20*L) ∧
    K⁻¹^2 + (K^400)⁻¹ ≤ exp (-20*L) := by
  have he : K^(-(1/100:ℝ)) ≤ exp (-100*L) := by
    rw [rpow_def_of_pos h.Kpos,exp_le_exp]
    linarith only [h.KL,h.L1]
  have hu : K⁻¹ ≤ exp (-100*L) := by simpa only [one_div] using h.atom
  have hh : (K^400)⁻¹ ≤ exp (-100*L) :=
    (inv_anti₀ h.Kpos (le_self_pow₀ h.hk (by decide))).trans hu
  have hk : K⁻¹ ^ 2 ≤ exp (-100*L) := by
    rw [inv_pow]
    exact (inv_anti₀ h.Kpos (le_self_pow₀ h.hk (by decide))).trans hu
  have hd : 4 * exp (-100*L) ≤ exp (-20*L) := absorb_exp (by linarith only [h.L1])
  constructor <;> linarith only [he,hu,hh,hk,hd,exp_pos (-100*L)]

omit [Fintype G] [Nonempty G] in
theorem price (h : Scale d D n K L) {x y : ℝ}
    (hx : x ≤ exp (-20*L))
    (hy : exp (-100*(D:ℝ)) * (y-x) ≤ exp (-20*L) + x) :
    exp (2*L)*y ≤ exp (-5*L) := by
  have hu : y-x ≤ exp (-10*L) := by
    apply le_of_mul_le_mul_left _ (exp_pos (-100*(D:ℝ)))
    rw [← exp_add]
    exact (hy.trans (by linarith only [hx] :
      exp (-20*L) + x ≤ 2 * exp (-20*L))).trans (absorb_exp (by
        linarith only [h.priceD,h.L1]))
  have hv : exp (-20*L) ≤ exp (-10*L) := exp_le_exp.mpr (by linarith only [h.L1])
  refine (mul_le_mul_of_nonneg_left (show y ≤ 2 * exp (-10*L) by linarith only [hx,hu,hv])
    (exp_pos _).le).trans ?_
  rw [mul_left_comm,← exp_add]
  exact absorb_exp (by linarith only [h.L1])

variable [AddCommMonoid M]

theorem pruned_price (h : Scale d D n K L) (hc : Balance.Close p μ L)
    (u : M × M → G → ℂ) (B : M → Finset (M × M)) (bad : M) (v : M → G → ℂ)
    (hs : ∀ a, ∀ i ∈ B a, i.1+i.2 = a ∧ a ≠ bad)
    (hu : ∀ i, i.1+i.2 ≠ bad → 0 < p.pair p i → size (u i) = 1)
    (hv : ∀ a, a ≠ bad → v a = mix u (p.pair p) (univ.filter fun i => i.1+i.2 = a))
    (hm : (p.pair p).prob (fun i => i ∉ B (i.1+i.2)) ≤ exp (-20*L))
    (hb : (∑ a, size (v a)) ≤ exp (-20*L)) :
    (μ.pair μ).prob (fun i => i ∉ prune (p.pair p) u (exp (-100*(D:ℝ))) (B (i.1+i.2))) ≤
      exp (-5*L) := by
  let t (i : M × M) := i.1+i.2
  refine (pair_price hc _).trans (price h hm ?_)
  refine (prune_miss (p.pair p) t u _ B (fun a i hi => (hs a i hi).1)).trans ?_
  exact (residual _ _ _ t bad v hs hu hv).trans (add_le_add hb le_rfl)

end LogRank.BalanceBook
