module
public import LogRank.PowersEncoding.Hereditary
public import LogRank.TensorProtocol

/-!
# Tensor bounds for every injective real encoding of Boolean values

The constants, and the small-density threshold at fixed degree and
exponent, are independent of the two real values.
-/

public section
namespace LogRank

theorem tensor_power_arbitrary : PowersEncoding.PowerBound :=
  PowersEncoding.power_bound tensor_power_bound

theorem fixed_tensor_power_arbitrary : PowersEncoding.FixedPowerBound :=
  PowersEncoding.fixed_power_bound tensor_power_arbitrary

theorem hereditary_tensor_power_arbitrary : PowersEncoding.HereditaryPower :=
  PowersEncoding.hereditary_power hereditary_tensor_power

theorem hereditary_tensor_subpower_arbitrary : PowersEncoding.HereditarySubpower :=
  PowersEncoding.hereditary_subpower hereditary_tensor_subpower

end LogRank
