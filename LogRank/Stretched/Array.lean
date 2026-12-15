module
public import LogRank.ArrayInverse
public import LogRank.Stretched.Inverse

/-! Arbitrary-scale quantitative inverse estimate. -/
public section
namespace LogRank

theorem quantitative_array_inverse : QuantitativeArrayInverse := by
  intro d hd D K hk hl
  exact array_of_threshold hk (stretched_threshold _ D
    (Nat.ceil_pos.mpr (by linarith)) rfl K hk hl)

end LogRank
