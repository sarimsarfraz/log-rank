module
public import LogRank.TangentArity.Repeat

/-! Products of square likelihoods and the two-coordinate moment formula. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I]

def cost (p q : Law Ω) := ∑ x, p x ^ 2 / q x

lemma cost_nn (p q : Law Ω) : 0 ≤ cost p q :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (q.nn _)

lemma cost_tensor (p q : I → Law Ω) :
    cost (tensor p) (tensor q) = ∏ i, cost (p i) (q i) := by
  simp only [cost,tensor_apply,← prod_pow,← prod_div_distrib]
  rw [← Fintype.prod_sum (fun i x => p i x ^ 2 / q i x)]

lemma cost_samples (I : Type) [Fintype I] [DecidableEq I] (p q : Law Ω) :
    cost (p.samples I) (q.samples I) = cost p q ^ Fintype.card I := by
  rw [← tensor_const,← tensor_const,cost_tensor,prod_const,card_univ]

lemma meanC_im (p : Law Ω) (f : Ω → ℂ) :
    (meanC p f).im = p.E (fun x => (f x).im) := by
  simp only [meanC,Complex.im_sum,Complex.im_ofReal_mul,E]

lemma meanC_tensor_update (p : I → Law Ω) (f : (I → Ω) → ℂ) (i : I) :
    meanC (tensor p) f =
      meanC (tensor p) (fun x => meanC (p i) (fun a => f (Function.update x i a))) := by
  apply Complex.ext
  · simp only [meanC_re]
    exact E_tensor_update p i _
  · simp only [meanC_im]
    exact E_tensor_update p i _

lemma meanC_tensor_coord (p : I → Law Ω) (f : Ω → ℂ) (i : I) :
    meanC (tensor p) (fun x => f (x i)) = meanC (p i) f := by
  rw [meanC_tensor_update p _ i]
  simp only [Function.update_self,meanC_const]

lemma meanC_star (p : Law Ω) (f : Ω → ℂ) :
    meanC p (fun x => star (f x)) = star (meanC p f) := by
  simp only [meanC,star_sum,star_mul',Complex.star_def,Complex.conj_ofReal]

lemma meanC_abs (p : Law Ω) (f : Ω → ℂ) :
    meanC p (fun x => f x * star (f x)) = (p.E (fun x => ‖f x‖^2):ℂ) := by
  simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,meanC_lift]

lemma meanC_correlation (p : I → Law Ω) (f : Ω → ℂ) (i j : I) (h : i ≠ j) :
    meanC (tensor p) (fun x => f (x i) * star (f (x j))) =
      meanC (p i) f * star (meanC (p j) f) := by
  rw [meanC_tensor_update p _ i]
  simp only [Function.update_self,Function.update_of_ne h.symm,
    meanC_mul_right,meanC_mul_left,meanC_star,meanC_tensor_coord]

lemma meanC_diag (p : I → Law Ω) (f : Ω → ℂ) (x : I → ℂ) (v : ℝ)
    (hm : ∀ i, meanC (p i) f = x i)
    (hs : ∀ i, (p i).E (fun z => ‖f z‖^2) = ‖x i‖^2 + v) (i j : I) :
    meanC (tensor p) (fun z => f (z i) * star (f (z j))) =
      x i * star (x j) + if i = j then (v:ℂ) else 0 := by
  by_cases h : i = j
  · subst j
    rw [meanC_abs,E_tensor_coord p i (fun z => ‖f z‖^2),hs,Complex.star_def,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_add,ite_eq_left rfl]
  rw [meanC_correlation p f i j h,hm,hm,ite_eq_right h,add_zero]

end LogRank.TangentArity.Transport

