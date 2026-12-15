module

public import LogRank.ScaleFock.Direction

/-!
# Multiplication by a linear form is adjoint to its directional derivative
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix
open scoped Classical Matrix

variable {W : Type} [Fintype W]

lemma factorial_succ (e : W →₀ ℕ) (w : W) :
    factorial (e + Finsupp.single w 1) = (e w + 1) * factorial e := by
  rw [factorial,Fintype.prod_eq_mul_prod_compl w,factorial,Fintype.prod_eq_mul_prod_compl w]
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorial_succ,mul_assoc]
  congr 2
  refine prod_congr rfl fun i hi => ?_
  rw [Finsupp.single_eq_of_ne (show i ≠ w by simpa using hi),add_zero]

lemma inner_X_mul (w : W) (p q : MvPolynomial W ℝ) :
    inner (X w * p) q = inner p (pderiv w q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [mul_comm,X,monomial_mul_monomial,mul_one,inner_monomial,inner_monomial,
      factorial_succ,coeff_pderiv]
    push_cast
    ring
  | add p q hp hq =>
    rw [mul_add,inner_add_left,hp,hq,inner_add_left]

lemma inner_linear_mul (f : W → ℝ) (p q : MvPolynomial W ℝ) :
    inner (linear f * p) q = inner p (direction f q) := by
  rw [linear,Finset.sum_mul,inner_sum_left,direction,inner_sum_right]
  exact sum_congr rfl fun _ _ => by
    rw [mul_assoc,inner_scale_left,inner_X_mul,inner_scale_right]

#print axioms inner_linear_mul

end LogRank.ScaleFock
