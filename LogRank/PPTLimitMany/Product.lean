module
public import LogRank.PPTLimitMany.Uniform

/-! The individual marginals of a repeated product recover each factor. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open scoped MatrixOrder

namespace Correction
open Sites

variable {A X : Type} {B R S : X → Type}
    [Fintype A] [Fintype X] [DecidableEq X] [∀ j, Fintype (B j)]
    [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]

lemma normalized {I : Type} [Fintype I] {P Q : State I} (c : ℂ) (h : P.A = c • Q.A) :
    P = Q := by
  have hh := P.tr
  rw [h,trace_smul,Q.tr,smul_eq_mul,mul_one] at hh
  rw [hh,one_smul] at h
  exact State.ext h

variable (α : State A) (β : ∀ j, State (B j))

lemma power_left : (productState R α β).leftMarg = α := by
  apply normalized (∑ z : Coords B R, ∏ j, ∏ i, (β j).A (z j i) (z j i))
  ext a b
  rw [State.leftMarg_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

variable (j : X) (s : R j)

def otherFactor (z : Other B R j s) :=
  (∏ t, (β j).A (z.1 t) (z.1 t)) *
    ∏ k, ∏ r, (β k.val).A (z.2 k r) (z.2 k r)

lemma product_entry (a : A) (p q : B j) (z : Other B R j s) :
    power R α β (atSite A B j s ((a,p),z)) (atSite A B j s ((a,q),z)) =
      (α.A a a * otherFactor β j s z) * (β j).A p q := by
  let f := atSite A B j s
  have hh (x y : System A B R) :
      power R α β x y = α.A x.1 y.1 *
      ((β j).A (f.symm x).1.2 (f.symm y).1.2 *
        ((∏ t, (β j).A ((f.symm x).2.1 t) ((f.symm y).2.1 t)) *
          ∏ k, ∏ r, (β k.val).A ((f.symm x).2.2 k r) ((f.symm y).2.2 k r))) := by
    rw [power,of_apply,Fintype.prod_eq_mul_prod_subtype_ne _ j,
      Fintype.prod_eq_mul_prod_subtype_ne _ s,mul_assoc]
    rfl
  rw [hh]
  simp only [f,Equiv.symm_apply_apply]
  change α.A a a * ((β j).A p q * otherFactor β j s z) = _
  ring

lemma power_right : (Sites.one (productState R α β) j s).rightMarg = β j := by
  apply normalized (∑ a, ∑ z, α.A a a * otherFactor β j s z)
  ext p q
  simp only [State.rightMarg_apply,Sites.one_apply,productState,product_entry,Matrix.smul_apply,
    smul_eq_mul,Finset.sum_mul]

end Correction

end LogRank.PPT
