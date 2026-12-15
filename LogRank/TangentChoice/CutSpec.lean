module
public import LogRank.TangentArity.Budget

/-! One uniform quantitative condition for all the spectral cuts. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

def CutStatement : Prop :=
  ∀ {I : Type} [Fintype I] {m j p L Lr : ℕ} {S k C r F : ℝ},
    1 ≤ m → (m:ℝ)+1 ≤ S → 2 ≤ p → 1 ≤ j → j ≤ 2*p →
    1 ≤ C → C ≤ F → 1 ≤ r → r ≤ F → (p:ℝ) ≤ F →
    10^20 ≤ F → F^100 ≤ log S → 1000 ≤ S →
    2 ≤ k → (log S)^(100*(L+Lr+1)) ≤ log k →
    1 ≤ (Fintype.card I:ℝ) → log (Fintype.card I:ℝ) ≤ S →
    (Fintype.card I:ℝ) ≤ k^r →
    CutBudget I m j S k (k^(1/100000:ℝ)) C (S^p) (1/S^(1000*p)) L Lr
end LogRank.TangentArity.Cut
