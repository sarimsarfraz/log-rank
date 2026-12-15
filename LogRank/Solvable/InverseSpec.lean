module
public import LogRank.Solvable.Fold

/-! A uniform inverse estimate for total Fourier weight on solvable groups. -/
@[expose] public section
noncomputable section
namespace LogRank.Solvable
open GroupEntropy GroupEntropy.Table Real
open scoped Classical

def Inverse : Prop :=
  ∀ (G A : Type) [Group G] [Fintype G] [Group.IsSolvable G] [Fintype A]
    (P : Table G A) (f : G → Bool) (r d : ℕ) (K : ℝ),
    (productMatrix f).rank ≤ r → 1 ≤ d → 1 ≤ K →
    10^15 * (10^9 * (d:ℝ))^3 ≤ log K → (r:ℝ) ≤ K^d →
    P.DegreeNoFold (P.probability f) (P.active (value f)) (K^500) (K^500)⁻¹ →
    P.magnitude (value f) ≤ K

end LogRank.Solvable
