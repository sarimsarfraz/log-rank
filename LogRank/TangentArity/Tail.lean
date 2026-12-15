module
public import LogRank.TangentArity.Events

/-!
# Exact finite upper-tail estimate

For any real-valued statistic the upper-tail probability, evaluated at
the random observation itself, stochastically dominates a uniform
variable. The bound below integrates a negative power directly by
peeling off the smallest observation, with no discretization loss.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω : Type} [Fintype Ω] (p : Law Ω) (f : Ω → ℝ) {ε : ℝ}

def tail (x : Ω) := p.prob (fun y => f x ≤ f y)

lemma tail_pos (hp : ∀ x, 0 < p x) (x : Ω) : 0 < tail p f x :=
  (hp x).trans_le (p.prob_ge (fun y => f x ≤ f y) le_rfl)

lemma tail_nn (x : Ω) : 0 ≤ -log (tail p f x) :=
  neg_nonneg.mpr (log_nonpos (p.prob_nn _) (p.prob_le_one _))

lemma tail_step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (he : 0 < ε) (he' : ε ≤ 1) :
    a ^ ε + ε * ((b-a) * b ^ (ε-1)) ≤ b ^ ε := by
  have hh := geom_mean_le_arith_mean2_weighted he.le (sub_nonneg.mpr he') ha hb.le
    (by ring)
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hb (1-ε))
  rw [add_mul,mul_assoc ε,mul_assoc (b-a),← rpow_add hb,← rpow_add hb,
    show ε - 1 + (1 - ε) = 0 by ring,show ε + (1 - ε) = 1 by ring,rpow_zero,rpow_one]
  linarith only [hh]

lemma tail_sum (hp : ∀ x, 0 < p x) (he : 0 < ε) (he' : ε ≤ 1) (S : Finset Ω) :
    ε * (∑ x ∈ S, p x * tail p f x ^ (ε-1)) ≤ (∑ x ∈ S, p x) ^ ε := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h,zero_rpow he.ne']
    obtain ⟨x,hx,hx'⟩ := S.exists_min_image f h
    let S' := S.erase x
    let a := ∑ y ∈ S', p y
    let b := ∑ y ∈ S, p y
    have ha : 0 ≤ a := sum_nonneg fun _ _ => p.nn _
    have hb : 0 < b := sum_pos (fun _ _ => hp _) h
    have hq : b ≤ tail p f x := by
      calc
        _ = ∑ y ∈ S, if f x ≤ f y then p y else 0 :=
          sum_congr rfl fun y hy => (ite_eq_left (hx' y hy)).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S)
          (fun y _ _ => by split; exact p.nn _; exact le_rfl)
    have hv := rpow_le_rpow_of_nonpos hb hq (sub_nonpos.mpr he')
    have hw := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (p.nn x)) he.le
    have hx'' : b-a = p x := sub_eq_iff_eq_add.mpr
      ((S.add_sum_erase (fun y => p y) hx).symm)
    have ht := tail_step ha hb he he'
    rw [hx''] at ht
    rw [← S.sum_erase_add _ hx,mul_add]
    exact (add_le_add (ih _ (erase_ssubset hx)) hw).trans ht

theorem tail_exp (hp : ∀ x, 0 < p x) (he : 0 < ε) (he' : ε ≤ 1) :
    p.E (fun x => exp ((1-ε)*(-log (tail p f x)))) ≤ 1/ε := by
  have hh := tail_sum p f hp he he' univ
  rw [p.total,one_rpow] at hh
  simp_rw [rpow_def_of_pos (tail_pos p f hp _) _,show ∀ x : Ω,
    log (tail p f x)*(ε-1) = (1-ε)*(-log (tail p f x)) from fun x => by ring] at hh
  exact (le_div_iff₀' he).mpr hh

end LogRank.TangentArity.Transport

