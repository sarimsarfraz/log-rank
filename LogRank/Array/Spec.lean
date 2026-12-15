module
public import LogRank.ArraySpec

/-! The threshold on log K and the loss in the logarithm of the
convolution bound are both quadratic in the support exponent. -/
@[expose] public section
namespace LogRank

def QuadraticArrayInverse : Prop :=
  ∀ d : ℝ, 1 ≤ d →
    let D : ℕ := 10^11 * ⌈d⌉₊
    ∀ K : ℝ, 1 ≤ K → 10^16 * (D:ℝ)^2 ≤ Real.log K →
      ArrayEstimate d K (Real.exp (-10^6*(D:ℝ)^2))

end LogRank
