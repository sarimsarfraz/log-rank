module
public import LogRank.PowersBlocks
public import LogRank.PowersPeel
public import LogRank.PowersComm

/-!
# Deterministic communication from tensor spans

The hereditary statements are unconditional. The other two declarations
explicitly take the general cube-root inequality for terminal submatrices.
-/
public section
namespace LogRank
open Powers PowersPeel

theorem tensor_rank_reduction : RankReduction := rank_reduction

theorem hereditary_tensor_power : HereditaryPower :=
  hereditary_power rank_reduction direct iterate

theorem hereditary_tensor_subpower : HereditarySubpower :=
  hereditary_subpower rank_reduction direct iterate

theorem tensor_bound_of_cube_root (h : CubeRoot) : PowerBound :=
  power_bound rank_reduction iterate h

theorem fixed_tensor_bound_of_cube_root (h : CubeRoot) : FixedPowerBound :=
  fixed_power_bound (tensor_bound_of_cube_root h)

end LogRank
