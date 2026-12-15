module

public import LogRank.ScaleFock.Inner

/-!
# Bilinearity in the two polynomial arguments
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix
open scoped Classical Matrix

variable {W I : Type} [Fintype W]

lemma inner_add_right (p q r : MvPolynomial W ℝ) :
    inner p (q+r) = inner p q + inner p r := by
  simp [inner,mul_add,sum_add_distrib]

lemma inner_add_left (p q r : MvPolynomial W ℝ) :
    inner (p+q) r = inner p r + inner q r := by
  rw [inner_comm,inner_add_right,inner_comm r p,inner_comm r q]

lemma inner_scale_right (r : ℝ) (p q : MvPolynomial W ℝ) :
    inner p (C r * q) = r * inner p q := by
  simp only [inner,coeff_C_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma inner_scale_left (r : ℝ) (p q : MvPolynomial W ℝ) :
    inner (C r * p) q = r * inner p q := by
  rw [inner_comm,inner_scale_right,inner_comm q p]

lemma inner_neg_right (p q : MvPolynomial W ℝ) : inner p (-q) = -inner p q := by
  simpa using inner_scale_right (-1) p q

lemma inner_neg_left (p q : MvPolynomial W ℝ) : inner (-p) q = -inner p q := by
  simpa using inner_scale_left (-1) p q

lemma inner_sub_right (p q r : MvPolynomial W ℝ) :
    inner p (q-r) = inner p q - inner p r := by
  rw [sub_eq_add_neg,inner_add_right,inner_neg_right,sub_eq_add_neg]

lemma inner_sub_left (p q r : MvPolynomial W ℝ) :
    inner (p-q) r = inner p r - inner q r := by
  rw [sub_eq_add_neg,inner_add_left,inner_neg_left,sub_eq_add_neg]

lemma inner_sum_left (s : Finset I) (p : I → MvPolynomial W ℝ) (q : MvPolynomial W ℝ) :
    inner (∑ i ∈ s, p i) q = ∑ i ∈ s, inner (p i) q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,inner_add_left,ih]

lemma inner_sum_right (s : Finset I) (p : MvPolynomial W ℝ) (q : I → MvPolynomial W ℝ) :
    inner p (∑ i ∈ s, q i) = ∑ i ∈ s, inner p (q i) := by
  rw [inner_comm,inner_sum_left]
  exact sum_congr rfl fun _ _ => inner_comm _ _

end LogRank.ScaleFock
