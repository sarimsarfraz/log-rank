module
public import LogRank.DyadicMoments.Blocks

/-! Cauchy–Schwarz compares a centered moment to the weighted return sum. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Moments
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park.Many

variable {G : Type} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
lemma total_product (v : G → ℝ) (m : ℕ) :
    ∑ x : Fin m → G, ∏ i, v (x i) = (∑ a, v a)^m := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) (a : G) => v a)]
  simp

lemma compare (a b : G → ℝ) (m : ℕ) (h : G) :
    (power (fun x => a x * b x) m h)^2 ≤
    (∑ x, a x ^ 2)^m * power (fun x => b x ^ 2) m h := by
  let S := fiber (Fin m) h
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun x => ∏ i, a (x i)) (fun x => ∏ i, b (x i))
  simp only [← prod_pow,← prod_mul_distrib] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => prod_nonneg fun _ _ => sq_nonneg _))
  rw [← total_product (fun x => a x^2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => prod_nonneg fun _ _ => sq_nonneg _)

lemma compare_price (c d : G → ℝ) (m : ℕ) :
    (power (cut c) m 0)^2 ≤
    (∑ x, c x^2 * exp (d x))^m * power (cut (fun x => exp (-d x))) m 0 := by
  let a (x : G) := c x * exp (d x/2)
  let b := cut (fun x => exp (-(d x/2)))
  have h₁ : (fun x => a x * b x) = cut c := by
    ext x
    by_cases hx : x = 0
    · simp [cut,b,hx]
    simp only [a,b,cut,ite_eq_right hx,mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one]
  have h₂ (x : G) : a x^2 = c x^2 * exp (d x) := by
    unfold a
    rw [mul_pow,sq (exp _),← exp_add,add_halves]
  have h₃ : (fun x => b x^2) = cut (fun x => exp (-d x)) := by
    ext x
    by_cases hx : x = 0
    · simp [b,cut,hx]
    simp only [b,cut,ite_eq_right hx,sq,← exp_add,← neg_add,add_halves]
  have h := compare a b m 0
  rw [h₁,h₃] at h
  simp_rw [h₂] at h
  exact h

theorem amplified (c d : G → ℝ) (hd : d 0 = 0) (m b : ℕ) :
    (b:ℝ)^m * (power (cut c) m 0)^2 ≤
    (∑ x, c x^2 * exp (d x))^m * power (fun x => exp (-d x)) (m*b) 0 := by
  have h := blocks (v := fun x => exp (-d x)) (fun _ => (exp_pos _).le)
    (by rw [hd,neg_zero,exp_zero]) m b 0
  refine (mul_le_mul_of_nonneg_left (compare_price c d m) (by positivity : 0 ≤ (b:ℝ)^m)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg
    (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (exp_pos _).le) _)

end LogRank.Dyadic.Moments
