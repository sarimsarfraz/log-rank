module

public import LogRank.ScaleFock.Bilinear

/-!
# Directional differentiation of finite products
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix
open scoped Classical Matrix

variable {W I : Type} [Fintype W]

@[simp] lemma direction_C (f : W → ℝ) (r : ℝ) : direction f (C r) = 0 := by
  simp [direction]

@[simp] lemma direction_X (f : W → ℝ) (w : W) : direction f (X w) = C (f w) := by
  simp [direction,pderiv_X,Pi.single_apply,mul_ite]

@[simp] lemma direction_zero (f : W → ℝ) : direction f 0 = 0 := by
  simp [direction]

@[simp] lemma direction_one (f : W → ℝ) : direction f 1 = 0 := by
  simp [direction]

lemma direction_add (f : W → ℝ) (p q : MvPolynomial W ℝ) :
    direction f (p + q) = direction f p + direction f q := by
  simp [direction,mul_add,sum_add_distrib]

lemma direction_sub (f : W → ℝ) (p q : MvPolynomial W ℝ) :
    direction f (p - q) = direction f p - direction f q := by
  simp [direction,mul_sub,sum_sub_distrib]

lemma direction_sum (f : W → ℝ) (s : Finset I) (p : I → MvPolynomial W ℝ) :
    direction f (∑ i ∈ s, p i) = ∑ i ∈ s, direction f (p i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,direction_add,ih]

lemma direction_scale (f : W → ℝ) (r : ℝ) (p : MvPolynomial W ℝ) :
    direction f (C r * p) = C r * direction f p := by
  simp only [direction,pderiv_C_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma direction_mul (f : W → ℝ) (p q : MvPolynomial W ℝ) :
    direction f (p*q) = direction f p * q + p * direction f q := by
  simp only [direction,pderiv_mul,Finset.sum_mul,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma direction_linear (f g : W → ℝ) : direction f (linear g) = C (f ⬝ᵥ g) := by
  rw [linear,direction_sum,dotProduct,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [direction_scale,direction_X,map_mul,mul_comm]

lemma direction_product [DecidableEq I] (f : W → ℝ) (s : Finset I)
    (p : I → MvPolynomial W ℝ) :
    direction f (∏ i ∈ s, p i) = ∑ i ∈ s, direction f (p i) * ∏ j ∈ s.erase i, p j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,direction_mul,ih,sum_insert hi,erase_insert hi,Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    rw [erase_insert_of_ne hne,prod_insert (fun h => hi (mem_of_mem_erase h)),mul_left_comm]

end LogRank.ScaleFock
