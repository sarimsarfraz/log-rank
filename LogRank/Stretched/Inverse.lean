module
public import LogRank.Stretched.Compare
public import LogRank.Heat.Short

/-!
# Quantitative convolution-square inverse theorem

The support may have arbitrary exponent, and the coefficient array may
have arbitrary complex phases. The parameters work for every d ≥ 1.
-/
public section
open Real
namespace LogRank

theorem stretched_threshold (d D : ℕ) (hd : 1 ≤ d) (hD : D = 10^9*d)
    (K : ℝ) (hk : 1 ≤ K) (hK : 10^15*(D:ℝ)^3 ≤ log K) :
    Threshold d K (exp (-30*(D:ℝ)^2)) := by
  refine Stretched.threshold_of_short hd hD hk hK ?_
  intro G _ _ η S hl hd' hs hcard hnf
  exact Heat.short_bound η hk hl (Nat.one_le_cast.mpr hd) hd' hs
    (by rw [rpow_natCast]; exact hcard) hnf

end LogRank
