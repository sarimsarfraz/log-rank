module

public import LogRank.GroupProtocol.Rank
public import LogRank.Bounded
public import LogRank.GroupFourier.Restriction

/-!
# Conditional means and sign density

These statements use counting measure divided by the group order. The
minority support bound is uniform over all translated restrictions.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Finset
namespace LogRank.GroupBranch

open Bounded GroupEntropy GroupEntropy.Table

variable {G : Type} [Group G] [Fintype G]

def slice (f : G → Bool) (H : Subgroup G) (u : G) (x : H) := f (u * x)

lemma slice_rank (f : G → Bool) (H : Subgroup G) (u : G) :
    (productMatrix (slice f H u)).rank ≤ (productMatrix f).rank := by
  unfold slice
  simpa only [mul_one] using product_rank_restriction f u 1 H

omit [Fintype G] in
lemma slice_value (f : G → Bool) (H : Subgroup G) (u : G) :
    value (slice f H u) = cut H u 1 (value f) := by
  ext x
  simp [value, slice, cut_apply]

lemma mean_sum (f : G → Bool) :
    ∑ x, sign (f x) = mean f * Fintype.card G := by
  rw [mean, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

lemma mean_bound (f : G → Bool) : |mean f| ≤ 1 := by
  rw [mean, abs_div, abs_of_pos (by positivity : (0:ℝ) < Fintype.card G),
    div_le_one (by positivity)]
  exact (abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_sign])

lemma gap_nn (f : G → Bool) : 0 ≤ gap f := sub_nonneg.mpr (mean_bound f)

omit [Group G] in
lemma gap_le_one (f : G → Bool) : gap f ≤ 1 := sub_le_self _ (abs_nonneg _)

lemma conditional_sum (f : G → Bool) (H : Subgroup G) (w : G → ℝ)
    (hw : ∀ g, ∀ x : H, w (g * x) = w g) :
    ∑ g, mean (slice f H g) * w g = ∑ g, sign (f g) * w g := by
  simp only [mean, slice, div_mul_eq_mul_div, sum_mul, ← sum_div]
  rw [sum_comm]
  have he (x : H) : ∑ g, sign (f (g * x)) * w g = ∑ g, sign (f g) * w g := by
    calc
      _ = ∑ g, sign (f (g * x)) * w (g * x) := sum_congr rfl fun g _ => by rw [hw]
      _ = _ := Equiv.sum_comp (Equiv.mulRight (x:G)) fun g => sign (f g) * w g
  simp only [he, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

lemma slice_mean (f : G → Bool) (H : Subgroup G) :
    ∑ g, mean (slice f H g) = mean f * Fintype.card G := by
  simpa only [mul_one, mean_sum] using conditional_sum f H (fun _ => 1) (fun _ _ => rfl)

def side (f : G → Bool) : Bool := decide (0 ≤ mean f)

omit [Group G] in
lemma side_mean (f : G → Bool) : sign (side f) * mean f = |mean f| := by
  by_cases h : 0 ≤ mean f
  · simp [side, sign, h, abs_of_nonneg h]
  simp [side, sign, h, abs_of_neg (not_le.mp h)]

lemma gap_count (f : G → Bool) :
    (Fintype.card G : ℝ) * gap f =
      2 * ((univ.filter fun x => f x ≠ side f).card : ℝ) := by
  have he (x : G) : 1 - sign (side f) * sign (f x) =
      if f x ≠ side f then (2:ℝ) else 0 := by
    cases side f <;> cases f x <;> norm_num [sign]
  have h := sum_congr (s₁ := univ) rfl (fun x _ => he x)
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, mean_sum,
    ← mul_assoc, side_mean, ← sum_filter, sum_const, nsmul_eq_mul] at h
  unfold gap
  linarith

lemma gap_lower {f : G → Bool} {R : ℕ} (hR : (productMatrix f).rank ≤ R)
    (hn : ¬ ∀ g, f g = f 1) : 1 ≤ ((R:ℝ) + 1) * gap f := by
  have hne : ∃ x, f x ≠ side f := by
    by_contra! hh
    exact hn fun g => (hh g).trans (hh 1).symm
  have hc : (Fintype.card G : ℝ) ≤ ((R:ℝ)+1) *
      ((univ.filter fun x => f x ≠ side f).card : ℝ) := by
    exact_mod_cast (minority_density f _ hne).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hR 1))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card G)
  rw [mul_left_comm _ ((R:ℝ)+1), gap_count]
  linarith

end LogRank.GroupBranch
