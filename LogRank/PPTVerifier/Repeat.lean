module
public import LogRank.PPTVerifier.Basic

/-! Discarding any unwanted copies of a repeated product leaves the original product. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Verifier
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {X : Type} {B : X → Type} {t : ℕ}

variable [Fintype X] [DecidableEq X] [∀ j, Fintype (B j)]

variable {A : Type} [Fintype A] {R S : X → Type} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]

omit [∀ j, DecidableEq (R j)] [DecidableEq X] in
lemma split_entry (e : Picks R S) (α : State A) (β : ∀ j, State (B j))
    (x y : System A B S) :
    power S α β x y =
      power R α β ((Sites.split A B e).symm x).1 ((Sites.split A B e).symm y).1 *
      ∏ j, ∏ r, (β j).A (((Sites.split A B e).symm x).2 j r)
        (((Sites.split A B e).symm y).2 j r) := by
  simp only [power,of_apply,split_symm,mul_assoc,← prod_mul_distrib]
  refine congrArg (_ * ·) (prod_congr rfl fun j _ => ?_)
  rw [← Equiv.prod_comp (Site.join (e j)) (fun s => (β j).A (x.2 j s) (y.2 j s)),
    Fintype.prod_sum_type]
  rfl

lemma product_marginal (e : Picks R S) (α : State A) (β : ∀ j, State (B j)) :
    marginal (productState S α β) e = productState R α β := by
  apply State.ext
  ext x y
  rw [marginal_apply]
  change ∑ z, power S α β (Sites.split A B e (x,z)) (Sites.split A B e (y,z)) =
    power R α β x y
  have h (j : X) : ∑ r, (β j).A r r = 1 := (β j).tr
  simp only [split_entry e α β,Equiv.symm_apply_apply,← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun j => fun z : Sites.Rest e j → B j =>
      ∏ s, (β j).A (z s) (z s))]
  have hh (j : X) : (∑ z : Sites.Rest e j → B j, ∏ s, (β j).A (z s) (z s)) = 1 := by
    rw [← Fintype.prod_sum (fun _ : Sites.Rest e j => fun r => (β j).A r r)]
    simp only [h,prod_const_one]
  simp only [hh,prod_const_one,mul_one]

theorem select_repeat (β : ∀ j, State (B j)) (z : Coins X t) :
    select (repeatProof t β) z = product β :=
  product_marginal (pick X t z) emptyRegister β

theorem completeness (M : Mat (Proofs B)) (t : ℕ) (β : ∀ j, State (B j)) :
    accept M (repeatProof t β) = readout M (product β).A := by
  simp only [accept,select_repeat,Law.E_const]

end LogRank.PPT.Verifier
