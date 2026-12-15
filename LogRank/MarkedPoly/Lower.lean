module

public import LogRank.MarkedPoly.Energy

/-!
# An autocorrelation lower bound for the marked square

The zero autocorrelation of the single-letter coefficients need not
be positive termwise. Averaging over the test first removes every
off-diagonal term of zero lag by letter orthogonality.
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {A M Ω B Δ : Type} [Fintype A] [AddCommMonoid A] [Fintype M] [Fintype Ω]
  [Fintype Δ] [Nonempty Δ]

variable {R Γ : Type} [Fintype Γ] [AddCommGroup Γ] [DecidableEq Γ]

theorem square_lower (s : Finset R) (k : R → Γ) (f : R → Δ → ℂ)
    (ho : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → k r = k t → ip (f r) (f t) = 0) :
    (∑ i ∈ s, energy (f i))^2 ≤
      ∑ z, energy (∑ p ∈ s ×ˢ s with k p.1 + k p.2 = z, f p.1 * f p.2) := by
  let cor := fun x => ∑ p ∈ s ×ˢ s with k p.1 - k p.2 = 0, f p.1 x * conj (f p.2 x)
  have hm : avg cor = ((∑ i ∈ s, energy (f i) : ℝ):ℂ) := by
    unfold cor
    rw [avg_sum,sum_filter,sum_product,Complex.ofReal_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [sum_eq_single_of_mem r hr]
    · rw [ite_eq_left (sub_self _),← ip_self,ip]
      exact avg_congr fun _ => mul_comm _ _
    intro t ht hn
    by_cases he : k r - k t = 0
    · rw [ite_eq_left he,← ho t ht r hr hn (sub_eq_zero.mp he).symm,ip]
      exact avg_congr fun _ => mul_comm _ _
    rw [ite_eq_right he]
  have hlo := pow_le_pow_left₀ (norm_nonneg _) (norm_avg_le cor) 2
  rw [hm,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hlo
  refine hlo.trans (((uniform Δ).sq_E_le _).trans ?_)
  simp only [energy,Finset.sum_apply,Pi.mul_apply]
  rw [← E_sum_finset]
  refine E_mono _ fun x _ => ?_
  rw [← Inventory.fibersEnergy,
    Inventory.autocorrelation_identity s k (fun r => f r x),Inventory.fibersEnergy]
  exact single_le_sum (f := fun t => ‖∑ p ∈ s ×ˢ s with k p.1 - k p.2 = t,
    f p.1 x * conj (f p.2 x)‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ (0:Γ))

namespace Scheme

variable (S : Scheme A M Ω B Δ) {D : ℕ} {L : ℝ}

def retained (L : ℝ) (x : Ω) (r : Record A M) : ℝ :=
  if r ∈ S.active L x then S.η x r else 0

def independent (L : ℝ) (x : Ω) (p : RecPair A M) : ℝ :=
  S.retained L x p.1 * S.retained L x p.2

def output (L : ℝ) (x : Ω) : ℝ :=
  ∑ t, energy (∑ p ∈ S.ready ×ˢ S.ready with code p = t,
    (√(S.independent L x p):ℂ) • S.product p)

section
omit [AddCommMonoid A] [Fintype Δ] [Nonempty Δ]

theorem retained_nn (L : ℝ) (x : Ω) (r : Record A M) : 0 ≤ S.retained L x r := by
  unfold retained
  split
  · exact nn _ _
  exact le_rfl

theorem retained_le (L : ℝ) (x : Ω) (r : Record A M) : S.retained L x r ≤ S.η x r := by
  unfold retained
  split
  · exact le_rfl
  exact nn _ _

theorem independent_nn (L : ℝ) (x : Ω) (p : RecPair A M) :
    0 ≤ S.independent L x p := mul_nonneg (S.retained_nn _ _ _) (S.retained_nn _ _ _)

theorem accepted (L : ℝ) (x : Ω) :
    (∑ r ∈ S.ready, S.retained L x r) = (S.η x).prob (fun r => r ∈ S.active L x) := by
  rw [prob,sum_subset (subset_univ S.ready) (f := S.retained L x)
    (fun r _ hr => by simp [retained,active,hr])]
  exact sum_congr rfl fun r _ => by
    by_cases hr : r ∈ S.active L x <;> simp [retained,hr]

def rejected (L : ℝ) (x : Ω) := (S.η x).prob (fun r => r ∉ S.active L x)

theorem accepted_add_rejected (L : ℝ) (x : Ω) :
    (∑ r ∈ S.ready, S.retained L x r) + S.rejected L x = 1 := by
  rw [S.accepted,rejected,prob,prob,← sum_add_distrib,← (S.η x).total]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : r ∈ S.active L x <;> simp [hr]

end

variable {S} (h : S.Estimates D L)
include h

theorem lower_one (x : Ω) : (1 - S.rejected L x)^2 ≤ S.output L x := by
  let f := fun r => (√(S.retained L x r):ℂ) • S.single r
  have horth : ∀ r ∈ S.ready, ∀ t ∈ S.ready, r ≠ t →
      Inventory.incidence r.2 = Inventory.incidence t.2 → ip (f r) (f t) = 0 := by
    intro r hr t ht hne he
    have hh := (h.orth r hr t ht hne).resolve_right
      (not_not.mpr (Inventory.injective_incidence he))
    unfold f
    rw [ip_smul_left,ip_smul,hh,mul_zero,mul_zero]
  have he : (∑ i ∈ S.ready, energy (f i)) = 1 - S.rejected L x := by
    rw [eq_sub_iff_add_eq,← S.accepted_add_rejected L x]
    apply congrArg (· + _)
    refine sum_congr rfl fun r hr => ?_
    unfold f
    rw [energy_root (S.retained_nn L x r),h.unit r hr,mul_one]
  rw [← he]
  refine (square_lower _ _ f horth).trans_eq ?_
  unfold output
  refine sum_congr rfl fun t _ => congrArg energy ?_
  refine sum_congr rfl fun p _ => ?_
  rw [independent,sqrt_mul (S.retained_nn _ _ _),Complex.ofReal_mul,product]
  ext y
  simp only [f,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  ring

theorem rejected_le : S.ν.E (S.rejected L) ≤ 2 * exp (-20*(D:ℝ)) := by
  have hu : S.ν.E (fun x => (S.η x).prob (fun r => r ∉ S.ready)) ≤ exp (-20*(D:ℝ)) := by
    simp only [η,post,prob_E,E_push,Heat.E_posterior]
    refine le_trans ?_ h.failure
    rw [prob_E]
    refine E_mono _ fun x _ => ?_
    by_cases hg : S.success x
    · simp [(mem_product.mp hg.1).1,hg]
    simp only [hg,not_false_eq_true,ite_true]
    split <;> norm_num
  rw [two_mul]
  refine le_trans ?_ (add_le_add hu h.prune)
  rw [← E_add]
  refine E_mono _ fun x _ => ?_
  simp only [rejected,prob,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  by_cases hr : r ∈ S.ready <;> by_cases hk : S.kept L x r <;>
    simp [active,hr,hk,(S.η x).nn]

theorem lower : 1/2 ≤ S.ν.E (S.output L) := by
  have hsmall : exp (-20*(D:ℝ)) ≤ 1/16 := by
    rw [neg_mul,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [h.big,add_one_le_exp (20*(D:ℝ))])
  have hh : 3/4 ≤ S.ν.E (fun x => 1 - S.rejected L x) := by
    rw [E_sub,E_const]
    linarith only [hsmall,rejected_le h]
  refine (show (1:ℝ)/2 ≤ (3/4:ℝ)^2 by norm_num).trans
    ((pow_le_pow_left₀ (by norm_num) hh 2).trans ((S.ν.sq_E_le _).trans ?_))
  exact S.ν.E_mono fun x _ => lower_one h x

end Scheme

end LogRank.MarkedPoly
