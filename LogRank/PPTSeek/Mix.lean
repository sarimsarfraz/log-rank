module
public import LogRank.PPTSeek.Spec

/-!
# One probability table followed by the mean of the remaining tables
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Seek
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Table

variable {X : Type} [Fintype X] {μ : Law X} {p q : X × X → ℝ} {m B C D : ℝ}

def average (m : ℝ) (p q : X × X → ℝ) :=
  (1/(m+1)) • p + (m/(m+1)) • q

lemma weights (hm : 0 ≤ m) : 1/(m+1)+m/(m+1) = 1 := by field_simp; ring

lemma average_cost (hm : 0 ≤ m) (hp : p ∈ feasible μ B)
    (hq : q ∈ feasible μ (C + (m-1)/2 * D)) (hc : C ≤ B + D) :
    average m p q ∈ feasible μ (B + m/2 * D) := by
  refine relax (mix_mem hp hq (by positivity) (by positivity) (weights hm)) ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add hc le_rfl) (by positivity : 0 ≤ m/(m+1)))).trans_eq ?_
  field_simp
  ring

lemma average_loss (hm : 0 ≤ m) (A : X → X → ℝ) (μ : Law X) (p q : X × X → ℝ) :
    (m+1)*loss μ A (average m p q) = loss μ A p + m*loss μ A q := by
  rw [average,loss_mix (weights hm)]
  field_simp

lemma optimize {m a b : ℝ} (hm : 0 < m) (ha : 0 ≤ a)
    (h : ∀ s : ℝ, 0 < s → m*b ≤ a/s + m*(s/2)) :
    b ≤ √(2*a/m) := by
  rw [mul_div_assoc]
  refine Table.optimize (div_nonneg ha hm.le) (fun s hs => ?_)
  apply le_of_mul_le_mul_left _ hm
  exact (h s hs).trans_eq (by field_simp)

end LogRank.PPT.Seek

