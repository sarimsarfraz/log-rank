module

public import LogRank.MarkedPoly.Lower
public import LogRank.MarkedPoly.Forecast

/-!
# Comparing the mass arrays

Removing rare or nonlocal single records costs twice their lost
mass for the pair. Predicting both actual records on the same sample
costs twice the probability of failed recovery.
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {A M Ω B Δ : Type} [Fintype A] [AddCommMonoid A] [Fintype M] [Fintype Ω]
  [Fintype Δ] [Nonempty Δ]

namespace Scheme

variable (S : Scheme A M Ω B Δ) {D : ℕ} {L : ℝ}

section
omit [AddCommMonoid A] [Fintype Δ] [Nonempty Δ]

private theorem swap_abs {Q : Type} [Fintype Q] (μ : Law Ω) (f : Q → Ω → ℝ) :
    (∑ q, |μ.E (f q)|) ≤ μ.E (fun y => ∑ q, |f q y|) := by
  rw [E_sum_finset]
  exact sum_le_sum fun q _ => μ.abs_E_le _

theorem predict_distance (x : Ω) :
    (∑ p, |S.α x p - S.predicted x p|) ≤
      2 * (S.post x).prob (fun y => ¬ S.success y) := by
  simp only [α,predicted,push_apply,prob_E,← E_sub]
  refine (swap_abs _ _).trans ?_
  rw [← E_mul_left]
  refine E_mono _ fun y _ => ?_
  by_cases hy : S.success y
  · rw [ite_eq_right (not_not.mpr hy),mul_zero]
    refine sum_nonpos fun p _ => ?_
    by_cases hp : S.record y = p <;> simp [S.predict_success hy,hp]
  rw [ite_eq_left hy,mul_one]
  have hh : (∑ p, ((if S.record y = p then (1:ℝ) else 0) +
      (if S.decode (S.tag y) (labels (S.record y)) = p then 1 else 0))) = 2 := by
    rw [sum_add_distrib]
    simp
    norm_num
  refine le_trans ?_ hh.le
  refine sum_le_sum fun p _ => ?_
  by_cases hp : S.predicts y p
  · rw [ite_eq_left hp,ite_eq_left hp.2]
    by_cases ha : S.record y = p <;> norm_num [ha]
  rw [ite_eq_right hp]
  split_ifs <;> norm_num

theorem retained_total (L : ℝ) (x : Ω) :
    (∑ r, S.retained L x r) = 1 - S.rejected L x := by
  rw [eq_sub_iff_add_eq,← S.accepted_add_rejected L x]
  exact congrArg (· + _) (sum_subset (subset_univ _) (fun r _ hr =>
    by simp [retained,active,hr])).symm

theorem discard_distance (L : ℝ) (x : Ω) :
    (∑ p : RecPair A M, |S.η x p.1 * S.η x p.2 - S.independent L x p|) ≤
      2 * S.rejected L x := by
  have he (p : RecPair A M) := mul_le_mul (S.retained_le L x p.1) (S.retained_le L x p.2)
    (S.retained_nn L x p.2) ((S.η x).nn p.1)
  simp only [independent,abs_of_nonneg (sub_nonneg.mpr (he _)),sum_sub_distrib,
    Fintype.sum_prod_type,← mul_sum,← sum_mul,Law.total,S.retained_total]
  nlinarith only [sq_nonneg (S.rejected L x)]

def distance (L : ℝ) (x : Ω) := ∑ p, |S.independent L x p - S.predicted x p|

theorem distance_bound (L : ℝ) (x : Ω) :
    S.distance L x ≤ 2 * S.rejected L x +
      (∑ p, |S.α x p - S.η x p.1 * S.η x p.2|) +
      2 * (S.post x).prob (fun y => ¬ S.success y) := by
  refine le_trans ?_ (add_le_add (add_le_add (S.discard_distance L x) le_rfl)
    (S.predict_distance x))
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have ht := abs_sub_le (S.independent L x p) (S.η x p.1 * S.η x p.2) (S.α x p)
  rw [abs_sub_comm (S.independent _ _ _) (_*_),
    abs_sub_comm (_*_) (S.α x p)] at ht
  exact (abs_sub_le _ (S.α x p) _).trans (add_le_add ht le_rfl)

end

theorem distance_le {S : Scheme A M Ω B Δ} (h : S.Estimates D L) :
    S.ν.E (S.distance L) ≤ 7 * exp (-20*(D:ℝ)) := by
  refine (S.ν.E_mono (fun x _ => S.distance_bound L x)).trans ?_
  rw [E_add,E_add,E_mul_left,E_mul_left]
  have he : S.ν.E (fun x => (S.post x).prob (fun y => ¬ S.success y)) =
      S.ν.prob (fun y => ¬ S.success y) := by
    simp only [post,prob_E,Heat.E_posterior]
  rw [he]
  linarith only [rejected_le h,h.close,h.failure]

end Scheme

end LogRank.MarkedPoly
