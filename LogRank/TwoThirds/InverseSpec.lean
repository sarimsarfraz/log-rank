module
public import LogRank.Solvable.Fold

/-! A uniform inverse estimate for total Fourier weight on solvable groups. -/
@[expose] public section
noncomputable section
namespace LogRank.TwoThirds
open GroupEntropy GroupEntropy.Table Real
open scoped Classical

def Inverse : Prop :=
  ∀ (G A : Type) [Group G] [Fintype G] [Group.IsSolvable G] [Fintype A]
    (P : Table G A) (f : G → Bool) (r d : ℕ) (K : ℝ),
    (productMatrix f).rank ≤ r → 1 ≤ d → 1 ≤ K →
    10^15 * (10^11 * (d:ℝ))^2 ≤ log K → log K ≤ 10^20 * (10^11 * (d:ℝ))^2 →
    (r:ℝ) ≤ K^d →
    P.DegreeNoFold (P.probability f) (P.active (value f)) (K^501) (K^501)⁻¹ →
    P.magnitude (value f) ≤ K

end LogRank.TwoThirds
