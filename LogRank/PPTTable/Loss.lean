module
public import LogRank.PPTTable.Convex

/-! Linearity of the signed excess over couplings. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Table
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real Set

variable {X : Type} [Fintype X] {μ : Law X} {B C : ℝ} {p q : X × X → ℝ}

/-- Excess of a same-input score over a paired score. -/
def loss (μ : Law X) (A : X → X → ℝ) (p : X × X → ℝ) : ℝ :=
  μ.E (fun x => A x x) - ∑ z, p z * A z.1 z.2

lemma continuous_loss (μ : Law X) (A : X → X → ℝ) : Continuous (loss μ A) := by
  unfold loss
  fun_prop

lemma loss_mix {a b : ℝ} (hs : a+b = 1) (μ : Law X) (A : X → X → ℝ) (p q : X × X → ℝ) :
    loss μ A (a • p + b • q) = a*loss μ A p + b*loss μ A q := by
  simp only [loss,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    sum_add_distrib,← Finset.mul_sum]
  linarith only [congrArg (fun t => t * μ.E (fun x => A x x)) hs]

lemma loss_shift (μ : Law X) (B : ℝ) (A : X → X → ℝ) (c : ℝ) :
    ConvexOn ℝ (feasible μ B) (fun p => loss μ A p-c) := by
  refine ⟨convex μ B,?_⟩
  intro p _ q _ a b _ _ hab
  dsimp only
  rw [loss_mix hab,smul_eq_mul,smul_eq_mul]
  linarith only [congrArg (fun t => t*c) hab]

lemma loss_neg (μ : Law X) (A : X → X → ℝ) (p : X × X → ℝ) :
    loss μ (fun x y => - A x y) p = -loss μ A p := by
  simp only [loss,Law.E,mul_neg,sum_neg_distrib]
  ring

lemma loss_sym (μ : Law X) (A : X → X → ℝ) (p : X × X → ℝ) :
    loss μ A (sym p) = μ.E (fun x => A x x) -
       ((∑ z, p z * A z.1 z.2) + ∑ z : X × X, p z.swap * A z.1 z.2)/2 := by
  rw [sym,loss_mix (by norm_num)]
  unfold loss
  simp only [Function.comp_apply]
  ring

lemma left_sign (μ : Law X) (A : X → X → ℝ) (p : X × X → ℝ) (hp : Raw μ p) :
    loss μ A p = ∑ x, ∑ y, p (x,y) * (A x x - A x y) := by
  rw [loss,Law.E,Fintype.sum_prod_type]
  simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,hp.2.1]

end LogRank.PPT.Table
