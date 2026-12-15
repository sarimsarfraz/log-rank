module

public import LogRank.GroupFourier.Product

/-! The distribution of irreducible blocks and the normalized sign square. -/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)


theorem magnitude_sub_le (f t : G → ℂ) :
    P.magnitude (f - t) ≤ P.magnitude f + P.magnitude t := by
  simp only [magnitude, weight, map_sub, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => norm_sub_le _ _

theorem magnitude_smul (c : ℂ) (f : G → ℂ) :
    P.magnitude (c • f) = ‖c‖ * P.magnitude f := by
  simp only [magnitude, weight, map_smul, norm_smul, mul_sum]

theorem magnitude_expand (a : A) (v : P.Space a) : P.magnitude (P.expand a v) = ‖v‖ := by
  rw [magnitude, sum_eq_single_of_mem a (mem_univ _), weight, hat_expand]
  intro b _ hb
  rw [weight, P.hat_expand_ne (Ne.symm hb), norm_zero]

lemma magnitude_const : P.magnitude 1 = 1 := by
  have h : P.expand P.triv (P.feat P.triv 1) = 1 := by
    ext g
    simp [expand_apply, feat_inner, theta]
  rw [← h, P.magnitude_expand, P.norm_feat]

variable (f : G → Bool)

def probability (a : A) := P.weight (value f) a / P.magnitude (value f)

def vector (a : A) := direction (P.hat a (value f))

def wave (a : A) := P.expand a (P.vector f a)

lemma magnitude_pos : 0 < P.magnitude (value f) := zero_lt_one.trans_le (P.magnitude_one f)

lemma probability_law : IsLaw (P.probability f) := by
  refine ⟨fun a => div_nonneg (P.weight_nonneg _ _) (P.magnitude_pos f).le, ?_⟩
  unfold probability
  rw [← sum_div]
  exact div_self (P.magnitude_pos f).ne'

lemma active_iff (a : A) : a ∈ P.active (value f) ↔ P.probability f a ≠ 0 := by
  simp [active, probability, weight, (P.magnitude_pos f).ne']

lemma vector_unit (a : A) (ha : P.probability f a ≠ 0) : ‖P.vector f a‖ = 1 :=
  norm_direction (mem_filter.mp ((P.active_iff f a).mpr ha)).2

lemma weighted_wave (a : A) :
    (P.probability f a : ℂ) • P.wave f a =
      (P.magnitude (value f) : ℂ)⁻¹ • P.component a (value f) := by
  rw [probability, Complex.ofReal_div, div_eq_inv_mul, mul_smul, wave,
    ← map_smul, weight, vector, direction_restore, component_apply]

lemma sum_waves :
    ∑ a, (P.probability f a : ℂ) • P.wave f a =
      (P.magnitude (value f) : ℂ)⁻¹ • value f := by
  simp only [P.weighted_wave, ← Finset.smul_sum]
  congr 1
  ext g
  simp only [Finset.sum_apply, P.sum_component]

def term (a b : A) : G → ℂ :=
  ((P.probability f a * P.probability f b : ℝ) : ℂ) • (P.wave f a * P.wave f b)

lemma term_bound (a b : A) :
    P.magnitude (P.term f a b) ≤ P.probability f a * P.probability f b := by
  have h := (P.probability_law f).1
  have hp := mul_nonneg (h a) (h b)
  rw [term, magnitude_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
  refine mul_le_of_le_one_right hp ((P.magnitude_product (P.vector f a) (P.vector f b)).trans ?_)
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_direction_le _)).trans (norm_direction_le _)

lemma total_terms : ∑ a, ∑ b, P.term f a b =
    ((P.magnitude (value f) : ℂ)⁻¹ ^ 2) • (1 : G → ℂ) := by
  have h : value f * value f = 1 := by
    ext g
    simp [value, ← sq, ← Complex.ofReal_pow]
  calc
    _ = (∑ a, (P.probability f a : ℂ) • P.wave f a) *
        (∑ b, (P.probability f b : ℂ) • P.wave f b) := by
      rw [sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [term, Complex.ofReal_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = _ := by rw [sum_waves, smul_mul_assoc, mul_smul_comm, smul_smul, h, sq]

lemma total_bound : P.magnitude (∑ a, ∑ b, P.term f a b) = (P.magnitude (value f))⁻¹ ^ 2 := by
  rw [P.total_terms, P.magnitude_smul, P.magnitude_const, mul_one, norm_pow, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (P.magnitude_pos f)]

end LogRank.GroupEntropy.Table
