module
public import LogRank.PPTUniversal
public import LogRank.PPTEntropy.Diagonal

/-! Compact sets of symmetric couplings at bounded information. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Table
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real Set

variable {X : Type} [Fintype X] {μ : Law X} {B C : ℝ} {p q : X × X → ℝ}

/-- An array formulation so that convex combinations are pointwise. -/
def Raw (μ : Law X) (p : X × X → ℝ) : Prop :=
  (∀ z, 0 ≤ p z) ∧ (∀ x, ∑ y, p (x,y) = μ x) ∧ (∀ y, ∑ x, p (x,y) = μ y)

def cost (μ : Law X) (p : X × X → ℝ) : ℝ :=
  ∑ z, p z * (log (p z) - log (μ z.1 * μ z.2))

def feasible (μ : Law X) (B : ℝ) : Set (X × X → ℝ) :=
  {p | Raw μ p ∧ (∀ x y, p (x,y) = p (y,x)) ∧ cost μ p ≤ B}

def Raw.law (h : Raw μ p) : Law (X × X) :=
  ⟨p,h.1,by rw [Fintype.sum_prod_type]; simp only [h.2.1,μ.total]⟩

lemma toLaw (h : p ∈ feasible μ B) :
    Coupling μ h.1.law ∧ info μ h.1.law ≤ B :=
  ⟨⟨h.1.2.1,h.1.2.2,h.2.1⟩,h.2.2⟩

lemma cost_eq (μ : Law X) (p : X × X → ℝ) : cost μ p =
    ∑ z, (-negMulLog (p z) - p z * log (μ z.1 * μ z.2)) := by
  simp only [cost,negMulLog_eq_neg,neg_neg,mul_sub]

lemma continuous_cost (μ : Law X) : Continuous (cost μ) := by
  simp_rw [show cost μ = fun p => ∑ z, (-negMulLog (p z) - p z * log (μ z.1 * μ z.2))
    from funext (cost_eq μ)]
  fun_prop

lemma compact (μ : Law X) (B : ℝ) : IsCompact (feasible μ B) := by
  have hclosed : IsClosed (feasible μ B) := by
    unfold feasible Raw
    simp only [ofPred_and,ofPred_forall]
    refine IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
      (IsClosed.inter ?_ (isClosed_le (continuous_cost μ) continuous_const))
    · exact isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z)
    · exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply _) (continuous_apply _)
  apply (isCompact_Icc (a := (0 : X × X → ℝ)) (b := 1)).of_isClosed_subset hclosed
  exact fun _ h => ⟨h.1.1,h.1.law.le_one⟩

end LogRank.PPT.Table
