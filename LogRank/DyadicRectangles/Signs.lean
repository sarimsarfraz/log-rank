module
public import LogRank.DyadicRectangles.Clean

/-!
# Cancellation forces opposite signs under two posterior draws
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Rectangle
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

variable {A : Type}

def side (S : Finset A) (x : A → ℝ) := ∑ a ∈ S, (max (x a) 0)^2

lemma side_nn (S : Finset A) (x : A → ℝ) : 0 ≤ side S x :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma side_eq (x : ℝ) : (max x 0)^2 + (max (-x) 0)^2 = x^2 := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    ring

lemma side_sum (S : Finset A) (x : A → ℝ) :
    side S x + side S (-x) = ∑ a ∈ S, (x a)^2 := by
  simp only [side,← sum_add_distrib,Pi.neg_apply,side_eq]

lemma side_le {S : Finset A} {M : ℝ} (hs : (S.card:ℝ) ≤ M) (x : A → ℝ) :
    side S x ≤ 2*(∑ a ∈ S, x a)^2 + 2*M*side S (-x) := by
  let u := fun a => max (x a) 0
  let v := fun a => max (-x a) 0
  have hx : (∑ a ∈ S, u a) = (∑ a ∈ S, x a) + (∑ a ∈ S, v a) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    unfold u v
    rcases le_total (x a) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),add_neg_cancel]
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
  have hy : side S x ≤ (∑ a ∈ S, u a)^2 :=
    sum_sq_le_sq_sum_of_nonneg (fun _ _ => le_max_right _ _)
  rw [hx] at hy
  have hz := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) v
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hz
  have ht : (∑ a ∈ S, v a)^2 ≤ M * side S (-x) :=
    hz.trans (mul_le_mul_of_nonneg_right hs (side_nn _ _))
  nlinarith only [hy,ht,sq_nonneg ((∑ a ∈ S, x a) - (∑ a ∈ S, v a))]

lemma min_le {P N m : ℝ} (hp : 0 ≤ P) (hn : 0 ≤ N) (hm : P+N ≤ m) :
    min P N ≤ 2 * (P*N/m) + (m-(P+N)) := by
  rcases ((add_nonneg hp hn).trans hm).eq_or_lt with h|h
  · have hh : P=0 := by linarith
    rw [hh,zero_mul,zero_div,min_eq_left hn]
    linarith
  rw [← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ h]
  rcases le_total P N with h'|h'
  · rw [min_eq_left h']
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ m-P by linarith),
      mul_le_mul_of_nonneg_left h' hp]
  · rw [min_eq_right h']
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ m-N by linarith),
      mul_le_mul_of_nonneg_left h' hn]

theorem signs {S : Finset A} {M m : ℝ} (hs : (S.card:ℝ) ≤ M) (x : A → ℝ)
    (hm : (∑ a ∈ S, x a^2) ≤ m) :
    m ≤ 2*(∑ a ∈ S, x a)^2 + (2+2*M)*(m-(∑ a ∈ S, x a^2)) +
      (2+4*M)*(side S x * side S (-x)/m) := by
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans hs
  have hp := side_le hs x
  have hn := side_le hs (-x)
  simp only [Pi.neg_apply,sum_neg_distrib,neg_sq,neg_neg] at hn
  rw [← side_sum] at hm ⊢
  have he := mul_le_mul_of_nonneg_left (min_le (side_nn S x) (side_nn S (-x)) hm)
    (show 0 ≤ 1+2*M by positivity)
  rcases le_total (side S x) (side S (-x)) with h|h
  · rw [min_eq_left h] at he
    linarith only [hn,he]
  · rw [min_eq_right h] at he
    linarith only [hp,he]

end LogRank.Dyadic.Rectangle
