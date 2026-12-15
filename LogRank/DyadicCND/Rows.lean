module
public import LogRank.DyadicCND.Scalar

/-!
# Summing over a fixed total

The two crossed terms use the squared-weight budget on the full fiber.
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

namespace Cross

lemma charge_left (x c : G → ℝ) :
    (∑ a, ∑ h, (x (a+h)^2 + x h^2)*c a) =
      2 * (∑ h, x h^2) * ∑ a, c a := by
  simp only [← sum_mul, sum_add_distrib, sum_shift _ (fun h => x h^2), ← two_mul, ← mul_sum]

lemma charge_right (x c : G → ℝ) :
    (∑ a, ∑ h, (x a^2 + x h^2)*c (a+h)) =
      2 * (∑ h, x h^2) * ∑ a, c a := by
  have hh (h : G) : (∑ a, c (a+h)) = ∑ a, c a := by
    simpa only [add_comm h] using sum_shift h c
  simp only [add_mul, sum_add_distrib]
  rw [sum_comm (f := fun a h => x h^2 * c (a+h))]
  simp only [← mul_sum, sum_shift, hh, ← sum_mul, ← two_mul, mul_assoc]

lemma sum_outer_sq (f : G → ℝ) :
    (∑ a, ∑ h, f a * f (a+h)) = (∑ a, f a)^2 := by
  simp only [← mul_sum, sum_shift, ← sum_mul, sq]

lemma sum_scalar {s : ℝ} (hs : 0 ≤ s) (x f : G → ℝ) (hx : ∀ a, 0 ≤ x a)
    (h : ∀ a h, f a * f (a+h) ≠ 0 → x a * x (a+h) ≤ x h ∧ x h ≤ 1) :
    2*s*((∑ a, ∑ h, x h^2*f a*f (a+h)) - (∑ a, x a*f a)^2) ≤
      4 * (∑ h, x h^2) * ∑ a, charge s (x a) (f a) := by
  have hh := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun j _ =>
    scalar hs (hx a) (hx (a+j)) (h a j)
  simp only [← mul_sum (a := 2*s), sum_sub_distrib, sum_add_distrib] at hh
  rw [sum_outer_sq (fun a => x a*f a), charge_left x (fun a => charge s (x a) (f a)),
    charge_right x (fun a => charge s (x a) (f a))] at hh
  linarith only [hh]

lemma pair_support {p w : Law G} {N : ℕ} {u : G → ℝ}
    (hu : ∀ a, u a ^ 2 = tilt p w N a) {t a : G} (ha : pair u t a ≠ 0) :
    0 < p a ∧ 0 < p (t-a) := by
  rw [← amplitude_support hu, ← amplitude_support hu]
  exact mul_ne_zero_iff.mp ha

lemma row {p w : Law G} {N : ℕ} {u : G → ℝ} {B s : ℝ} (hs : 0 ≤ s)
    (hf : ∀ a b, 0 < p a → 0 < p b → ∑ x, k w N x (a+b-x)^2 ≤ B)
    (hsw : SplitSandwich p w N) (hu : ∀ a, u a ^ 2 = tilt p w N a) (t : G) :
    2*s*(form w N u t - square w N u t) ≤
      4 * B * ∑ a, charge s (weight w N t a) (pair u t a) := by
  by_cases he : ∀ a, pair u t a = 0
  · simp [form, square, he, charge]
  push Not at he
  obtain ⟨a,ha⟩ := he
  obtain ⟨ha₁,ha₂⟩ := pair_support hu ha
  have hb : (∑ h, weight w N t h^2) ≤ B := by
    simpa only [weight, add_sub_cancel] using hf a (t-a) ha₁ ha₂
  refine (sum_scalar hs (weight w N t) (pair u t) (fun x => (weight_pos _ _ _ x).le) ?_).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num))
      (sum_nonneg fun _ _ => charge_nonneg _ _ _))
  intro x j hn
  obtain ⟨hx,hj⟩ := mul_ne_zero_iff.mp hn
  exact hsw t x j (pair_support hu hx).1 (pair_support hu hx).2
    (pair_support hu hj).1 (pair_support hu hj).2

end Cross
end LogRank.Dyadic
