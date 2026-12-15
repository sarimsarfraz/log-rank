module
public import LogRank.PPTEntropy.Diagonal

/-! Subadditivity for a nonnegative array with prescribed marginals. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L]

/-- Classical entropy estimate from the two marginals, including zero weights. -/
lemma subadditive (p : Law X) (q : Law Y) (w : X → Y → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (h₁ : ∀ x, ∑ y, w x y = p x) (h₂ : ∀ y, ∑ x, w x y = q y) :
    ∑ x, ∑ y, negMulLog (w x y) ≤ p.H + q.H := by
  have he (x : X) (y : Y) :
      negMulLog (w x y) ≤
        p x*q y - w x y - w x y * log (p x) - w x y * log (q y) := by
    rcases (hw x y).eq_or_lt with h|h
    · rw [← h,negMulLog_zero,sub_zero,zero_mul,sub_zero,zero_mul,sub_zero]
      exact mul_nonneg (p.nn _) (q.nn _)
    have hp : 0 < p x := h.trans_le
      ((single_le_sum (fun b _ => hw x b) (mem_univ y)).trans_eq (h₁ x))
    have hq : 0 < q y := h.trans_le
      ((single_le_sum (fun a _ => hw a y) (mem_univ x)).trans_eq (h₂ y))
    have hr := Law.log_ratio _ _ h.le (mul_pos hp hq).le (fun _ => mul_pos hp hq)
    rw [log_mul hp.ne' hq.ne'] at hr
    rw [negMulLog_eq_neg]
    linarith only [hr]
  have ht : ∑ x, ∑ y, w x y * log (q y) = -q.H := by
    rw [sum_comm]
    simp only [← Finset.sum_mul,h₂,Law.H,Law.E,neg_neg]
  have hu : ∑ x, ∑ y, w x y * log (p x) = -p.H := by
    simp only [← Finset.sum_mul,h₁,Law.H,Law.E,neg_neg]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => he x y).trans ?_
  simp only [sum_sub_distrib,ht,hu,h₁,← Finset.mul_sum,q.total,mul_one]
  linarith

end LogRank.PPT
