module
public import LogRank.Solvable.Fold
public import LogRank.Sections.Basic

/-! The inverse hypothesis for groups with controlled nonabelian simple sections. -/
@[expose] public section
noncomputable section
namespace LogRank.SectionDescent
open GroupEntropy GroupEntropy.Table Real
open scoped Classical

def Inverse : Prop :=
  ∀ (G A : Type) [Group G] [Fintype G] [Fintype A]
    (P : Table G A) (f : G → Bool) (r d : ℕ) (K : ℝ),
    Sections.Small G (K^7) →
    (productMatrix f).rank ≤ r → 1 ≤ d → 1 ≤ K →
    10^15 * (10^11 * (d:ℝ))^2 ≤ log K → log K ≤ 10^20 * (10^11 * (d:ℝ))^2 →
    (r:ℝ) ≤ K^d →
    P.DegreeNoFold (P.probability f) (P.active (value f)) (K^501) (K^501)⁻¹ →
    P.magnitude (value f) ≤ K

end LogRank.SectionDescent
