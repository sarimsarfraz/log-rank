module
public import LogRank.PPTVerifier.Basic
public import LogRank.PPTSwaps.Average

/-! Uniform bits and uniform slots yield the same retained state as independent symmetrization. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Verifier
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {X : Type} {B : X → Type} {t : ℕ}

variable [Fintype X] [DecidableEq X] [∀ j, Fintype (B j)]

lemma independent (f : X → Fin (2^t) → ℝ) :
    (equiprobable (Coins X t)).E (fun z => ∏ j, f j (address t (z j))) =
      ∏ j, (equiprobable (Fin (2^t))).E (f j) := by
  have he (j : X) : ∑ z, f j (address t z) = ∑ s, f j s := (address t).sum_comp _
  simp only [equiprobable_E,Coins,Fintype.card_pi,Fintype.card_congr (address t),
    Nat.cast_prod,prod_mul_distrib,prod_div_distrib,prod_const_one]
  rw [← Fintype.prod_sum (fun j z => f j (address t z))]
  simp only [he]

lemma uniform (e : Picks (Single X) (Many X t)) (F : Picks (Single X) (Many X t) → ℝ) :
    (equiprobable (Coins X t)).E (fun z => F (pick X t z)) = (draws e).E F := by
  rw [equiprobable_E,draws_E,Fintype.card_congr (pick X t),Equiv.sum_comp (pick X t) F]

lemma mean_entry {Y I : Type} [Fintype Y] [Fintype I] (μ : Law Y) (M : Y → State I)
    (x y : I) : (mean μ M).A x y =
      (μ.E (fun i => ((M i).A x y).re) : ℂ) +
        (μ.E (fun i => ((M i).A x y).im) : ℂ) * Complex.I := by
  simp only [mean,Matrix.sum_apply,Matrix.smul_apply,Law.E,Complex.ofReal_sum,Finset.sum_mul,
    ← sum_add_distrib,Complex.ofReal_mul,Complex.real_smul,mul_assoc,← mul_add,Complex.re_add_im]

theorem selected_state (G : State (Slots B t)) (e : Picks (Single X) (Many X t)) :
    mean (equiprobable (Coins X t)) (select G) = marginal (symmetrize G) e := by
  rw [Swaps.marginal_mean]
  apply State.ext
  ext x y
  rw [mean_entry,mean_entry]
  simp only [select]
  rw [uniform e (fun a => ((marginal G a).A x y).re),
    uniform e (fun a => ((marginal G a).A x y).im),
    ← permutation_symm,← permutation_symm]

theorem accept_eq (M : Mat (Proofs B)) (G : State (Slots B t))
    (e : Picks (Single X) (Many X t)) :
    accept M G = readout M (marginal (symmetrize G) e).A := by
  rw [← selected_state,Swaps.readout_mean]
  rfl

end LogRank.PPT.Verifier
