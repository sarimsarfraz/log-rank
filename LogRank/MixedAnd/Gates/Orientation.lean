module
public import LogRank.MixedAnd.Gates.Spec

/-!
# Weighted pair counting

A pair of distinct labels must be charged in at least one direction.
Ties may be charged in both directions. The argument works for
arbitrary nonnegative real weights, including zero total weight.
-/

@[expose] public section
noncomputable section
namespace LogRank.Gates
open Finset
open scoped Classical

variable {A : Type} {K : Finset A} {w : A → ℝ} {b c : ℕ}

private def weight (K : Finset A) (w : A → ℝ) (R : A → A → Prop) :=
  ∑ i ∈ K, ∑ j ∈ K, if R i j then w i * w j else 0

private lemma weight_le (hw : ∀ a ∈ K, 0 ≤ w a) (R : A → A → Prop)
    (h : ∀ i ∈ K, (∑ j ∈ K with R i j, w j) ≤ b) :
    weight K w R ≤ (∑ i ∈ K, w i) * b := by
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_filter,← mul_sum]
  exact mul_le_mul_of_nonneg_left (h i hi) (hw i hi)

lemma orientation (hw : ∀ a ∈ K, 0 ≤ w a) (same out : A → A → Prop)
    (hor : ∀ i ∈ K, ∀ j ∈ K, same i j ∨ out i j ∨ out j i)
    (hs : ∀ i ∈ K, (∑ j ∈ K with same i j, w j) ≤ b)
    (ho : ∀ i ∈ K, (∑ j ∈ K with out i j, w j) ≤ c) :
    (∑ i ∈ K, w i) ≤ ((b+2*c : ℕ) : ℝ) := by
  let m := ∑ i ∈ K, w i
  by_cases hp : 0 < m
  · have htw : weight K w (fun i j => out j i) = weight K w out := by
      unfold weight
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm]
    have h : m*m ≤ weight K w same + weight K w out + weight K w (fun i j => out j i) := by
      unfold m weight
      rw [sum_mul,← sum_add_distrib,← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
      refine sum_le_sum fun j hj => ?_
      have hnn := mul_nonneg (hw i hi) (hw j hj)
      rcases hor i hi j hj with h|h|h
      · rw [ite_eq_left h]
        split_ifs <;> linarith
      · rw [ite_eq_left h]
        split_ifs <;> linarith
      rw [ite_eq_left h]
      split_ifs <;> linarith
    rw [htw] at h
    apply le_of_mul_le_mul_left _ hp
    refine (h.trans (add_le_add (add_le_add (weight_le hw same hs) (weight_le hw out ho))
      (weight_le hw out ho))).trans_eq ?_
    push_cast
    unfold m
    ring
  exact (le_of_not_gt hp).trans (Nat.cast_nonneg _)

end LogRank.Gates
