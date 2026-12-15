module

public import LogRank.SwapSpec

/-!
# Escape by reversibility

Consider selected states labelled injectively by elements of a finite
space. The resampling kernel has zero phase mean on each selected row.
In the weighted sum of phase differences, detailed balance cancels
every transition between selected states. Thus only transitions out
of the selection can contribute.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Inventory

variable {I A : Type} [Fintype A] [DecidableEq A] {s : Finset I}
  {a : I → A} {w : I → ℝ} {σ : A → ℂ} {Q : A → A → ℝ}

def outside (Q : A → A → ℝ) (t : Finset A) (x : A) : ℝ :=
  ∑ y ∈ univ \ t, Q x y

lemma outside_nn {x : A} (hq : IsLaw (Q x)) (t : Finset A) :
    0 ≤ outside Q t x := sum_nonneg fun y _ => hq.1 y

lemma outside_le {x : A} (hq : IsLaw (Q x)) (t : Finset A) :
    outside Q t x ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun y _ _ => hq.1 y)).trans_eq hq.2

lemma square_sum (s : Finset I) (v : I → ℝ) :
    (∑ i ∈ s, v i) ^ 2 ≤ s.card * ∑ i ∈ s, v i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) v

omit [Fintype A] in
private lemma zero_internal (ha : Set.InjOn a s)
    (hr : ∀ i ∈ s, ∀ j ∈ s, w i * Q (a i) (a j) = w j * Q (a j) (a i)) (σ : A → ℂ) :
    (∑ i ∈ s, ∑ y ∈ s.image a, (w i * Q (a i) y) • (σ (a i) - σ y)) = 0 := by
  simp only [sum_image ha]
  let F := fun i j => (w i * Q (a i) (a j)) • (σ (a i) - σ (a j))
  have he : (∑ i ∈ s, ∑ j ∈ s, F i j) = -(∑ i ∈ s, ∑ j ∈ s, F i j) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    dsimp only [F]
    rw [hr j hj i hi, ← smul_neg, neg_sub]
  have hz := add_eq_zero_iff_eq_neg.mpr he
  rw [← two_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

omit [DecidableEq A] in
private lemma row_diff {x : A} (hq : IsLaw (Q x)) (hm : (∑ y, Q x y • σ y) = 0) (c : ℝ) :
    (∑ y, (c * Q x y) • (σ x - σ y)) = c • σ x := by
  simp only [mul_smul, smul_sub, ← smul_sum, sum_sub_distrib, ← sum_smul, hm, hq.2,
    one_smul, smul_zero, sub_zero]

theorem cross_norm (hw : ∀ i ∈ s, 0 ≤ w i) (ha : Set.InjOn a s)
    (hu : ∀ y, ‖σ y‖ = 1) (hq : ∀ i ∈ s, IsLaw (Q (a i)))
    (hm : ∀ i ∈ s, (∑ y, Q (a i) y • σ y) = 0)
    (hr : ∀ i ∈ s, ∀ j ∈ s, w i * Q (a i) (a j) = w j * Q (a j) (a i)) :
    ‖∑ i ∈ s, w i • σ (a i)‖ ≤ 2 * ∑ i ∈ s, w i * outside Q (s.image a) (a i) := by
  let F := fun i y => (w i * Q (a i) y) • (σ (a i) - σ y)
  have he : (∑ i ∈ s, w i • σ (a i)) = ∑ i ∈ s, ∑ y ∈ univ \ s.image a, F i y := by
    rw [← add_zero (∑ i ∈ s, ∑ y ∈ univ \ s.image a, F i y),
      ← zero_internal ha hr σ, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_sdiff (subset_univ _)]
    exact (row_diff (hq i hi) (hm i hi) (w i)).symm
  rw [he, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [outside, mul_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  have hn := mul_nonneg (hw i hi) ((hq i hi).1 y)
  dsimp only [F]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn, mul_comm (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hn
  exact (norm_sub_le _ _).trans (by rw [hu, hu]; norm_num)

theorem cross_square (hw : ∀ i ∈ s, 0 ≤ w i) (ha : Set.InjOn a s)
    (hu : ∀ y, ‖σ y‖ = 1) (hq : ∀ i ∈ s, IsLaw (Q (a i)))
    (hm : ∀ i ∈ s, (∑ y, Q (a i) y • σ y) = 0)
    (hr : ∀ i ∈ s, ∀ j ∈ s, w i * Q (a i) (a j) = w j * Q (a j) (a i)) :
    ‖∑ i ∈ s, w i • σ (a i)‖ ^ 2 ≤
      4 * (s.card : ℝ) * ∑ i ∈ s, w i ^ 2 * outside Q (s.image a) (a i) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (cross_norm hw ha hu hq hm hr) 2).trans ?_
  rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (square_sum _ _).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_)
    (Nat.cast_nonneg _))
  rw [mul_pow, sq (outside _ _ _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (outside_nn (hq i hi) _)
    (outside_le (hq i hi) _)) (sq_nonneg _)

end LogRank.Inventory
