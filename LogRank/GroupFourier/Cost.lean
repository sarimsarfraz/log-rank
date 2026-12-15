module

public import LogRank.GroupFourier.Resample

/-!
# Integrated cost of equal-key resampling

The contribution of the squared norm of the conditional mean is at
most the total Fourier weight of the regular part of the sign square.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)


open GroupTests GroupFusion

variable (f : G → Bool)

lemma datum_norm (z : A) (e : A × A) : ‖P.datum f z e‖ ≤ 1 := by
  refine (single_le_sum (f := P.weight (P.wave f e.1 * P.wave f e.2))
    (fun _ _ => norm_nonneg _) (mem_univ z)).trans ?_
  refine (P.magnitude_product (P.vector f e.1) (P.vector f e.2)).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_direction_le _)).trans (norm_direction_le _)

lemma mean_norm (a b : A) : ‖(P.data f).mean a b‖ ≤ 1 := by
  let D := P.data f
  calc
    _ ≤ ∑ e : A × A, ‖(D.Q a b e.1 e.2 : ℂ) • D.W a b e‖ := norm_sum_le _ _
    _ ≤ ∑ e : A × A, D.Q a b e.1 e.2 := by
      refine sum_le_sum fun e _ => ?_
      have hn := D.swap.nonneg a b e.1 e.2
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
      exact mul_le_of_le_one_right hn (P.datum_norm f _ e)
    _ ≤ 1 := by
      rw [Fintype.sum_prod_type]
      exact D.swap.row a b

lemma mean_zero {a b : A} (h : ¬ P.eligible f a b) : (P.data f).mean a b = 0 := by
  unfold Data.mean
  refine sum_eq_zero fun e _ => ?_
  have he : (P.data f).Q a b e.1 e.2 = 0 := by simp [data, reference, h]
  rw [he, Complex.ofReal_zero, zero_smul]

def rate (z : A) : ℝ :=
  P.weight (P.kept f) z / fiberMass P.key (P.probability f) (P.eligible f) (P.key z)

lemma rate_nonneg (z : A) : 0 ≤ P.rate f z :=
  div_nonneg (norm_nonneg _) (fiberMass_nn _ _ (P.probability_law f) _)

lemma rate_eq {a b : A} (hr : P.eligible f a b) :
    P.rate f (P.target a b) = ‖(P.data f).mean a b‖ := by
  have h := congrArg norm (P.mean_scaled f hr)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (P.mass_pos f hr)] at h
  rw [rate, ← P.target_key hr.1, div_eq_iff (P.mass_pos f hr).ne', mul_comm]
  exact h.symm

lemma rate_bound (a b : A) :
    P.probability f a * P.probability f b * ‖(P.data f).mean a b‖ ^ 2 ≤
      ∑ z, fiberWeight P.key (P.probability f) (P.eligible f) (P.key z) a b * P.rate f z := by
  have hp := P.probability_law f
  have hn (z : A) (_ : z ∈ (univ : Finset A)) := mul_nonneg
    (fiberWeight_nn P.key (P.eligible f) hp (P.key z) a b) (P.rate_nonneg f z)
  by_cases h : P.eligible f a b
  · refine le_trans ?_ (single_le_sum hn (mem_univ (P.target a b)))
    rw [fiberWeight, ite_eq_left ⟨h, P.target_key h.1⟩, P.rate_eq f h, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (norm_nonneg _) (P.mean_norm f a b)) (mul_nonneg (hp.1 _) (hp.1 _))
  rw [P.mean_zero f h, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
  exact sum_nonneg hn

theorem sum_means :
    ∑ a, ∑ b, P.probability f a * P.probability f b * ‖(P.data f).mean a b‖ ^ 2 ≤
      P.magnitude (P.kept f) := by
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => P.rate_bound f a b).trans ?_
  simp_rw [sum_comm (f := fun (b z : A) =>
    fiberWeight P.key (P.probability f) (P.eligible f) (P.key z) _ b * P.rate f z)]
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  simp only [← sum_mul, rate]
  let m := fiberMass P.key (P.probability f) (P.eligible f) (P.key z)
  change m * (P.weight (P.kept f) z / m) ≤ P.weight (P.kept f) z
  by_cases h : m = 0
  · rw [h, zero_mul]
    exact norm_nonneg _
  rw [mul_div_cancel₀ _ h]

variable {B K : ℝ}

lemma irregular_bound (hi : P.SmallImages (P.active (value f)) B)
    (hn : P.NoFold (P.probability f) (P.active (value f)) K B) (hk : 1 ≤ K) (hb : 0 ≤ B) :
    irregularMass (P.probability f) (P.eligible f) ≤ 2 * K⁻¹ := by
  have hh : bits (⊤ : Subgroup G).index + B ≤ K * B := by
    simpa [bits] using le_mul_of_one_le_left hb hk
  refine le_trans ?_ (P.pair_fail hi hn (P.probability_law f)
    (fun a => (P.active_iff f a).mpr) hb (zero_le_one.trans hk) hh)
  refine le_of_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
  by_cases ha : P.probability f a = 0 <;> by_cases hb' : P.probability f b = 0 <;>
    simp [eligible, ha, hb']

theorem cost_bound (hi : P.SmallImages (P.active (value f)) B)
    (hn : P.NoFold (P.probability f) (P.active (value f)) K B) (hk : 1 ≤ K) (hb : 0 ≤ B) :
    (P.data f).cost ≤ 4 * K⁻¹ + (P.magnitude (value f))⁻¹ ^ 2 := by
  have he := P.irregular_bound f hi hn hk hb
  rw [Data.cost]
  refine (add_le_add he (P.sum_means f)).trans ?_
  linarith [P.kept_bound f]

end LogRank.GroupEntropy.Table
