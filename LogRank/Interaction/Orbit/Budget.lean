module
public import LogRank.Interaction.Orbit.CrossDetect

/-! Explicit polynomial form of the detector cost. -/

@[expose] public section
noncomputable section
namespace LogRank.Interaction
open Real

variable {m d R t : ℝ}

theorem shiftBudget_le (hm : 1 ≤ m) (hd : 1 ≤ d) (hr : 1 ≤ R)
    (hmt : m ≤ t) (hdt : log d ≤ t) (hrt : log R ≤ t) :
    shiftBudget m d R ≤ 64 * 10^8 * t^4 := by
  have h : 1 ≤ t := hm.trans hmt
  have hh := log_nonneg hd
  have hh' := log_nonneg hr
  calc
    _ ≤ 32 * 10^8 * t^2 * (2*t) * t := by
      unfold shiftBudget
      have hu : 1 + log d ≤ 2*t := by linarith
      gcongr
    _ = _ := by ring

theorem crossBudget_le (hm : 1 ≤ m) (hd : 1 ≤ d) (hr : 1 ≤ R)
    (hmt : m ≤ t) (hdt : log d ≤ t) (hrt : log R ≤ t) :
    crossBudget m d R ≤ (64 * 10^8 + 3) * t^4 := by
  have h : 1 ≤ t := hm.trans hmt
  have ht : t ≤ t^4 := le_self_pow₀ h (by decide)
  unfold crossBudget
  linarith only [shiftBudget_le hm hd hr hmt hdt hrt,hmt,hrt,ht]

/-- Taking t to bound the surprise and both log scales suffices. -/
theorem detectorBudget_le (hm : 1 ≤ m) (hd : 1 ≤ d) (hr : 1 ≤ R)
    (hmt : m ≤ t) (hdt : log d ≤ t) (hrt : log R ≤ t) :
    detectorBudget m d R ≤ 4 * 10^10 * t^5 := by
  have ht : 1 ≤ t := hm.trans hmt
  have hp : 0 ≤ t := zero_le_one.trans ht
  have hh := log_nonneg hd
  calc
    _ ≤ (64 * 10^8 + 3) * t^4 * (5*t) := mul_le_mul
      (crossBudget_le hm hd hr hmt hdt hrt) (by linarith) (by positivity) (by positivity)
    _ = (5 * (64 * 10^8 + 3)) * t^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end LogRank.Interaction
