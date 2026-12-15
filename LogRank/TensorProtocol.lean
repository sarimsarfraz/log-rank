module
public import LogRank.Powers
public import LogRank.SongZhang

/-!
# Communication from the tensor span of the full matrix

The general cube-root protocol used at the terminal rectangles is proved
in this project. Both conclusions here use the tensor span of the original
matrix. Neither imposes a separate power-saving condition on submatrices.
-/

public section
namespace LogRank

theorem tensor_power_bound : Powers.PowerBound :=
  tensor_bound_of_cube_root SongZhang.cube_root

theorem fixed_tensor_power_bound : Powers.FixedPowerBound :=
  fixed_tensor_bound_of_cube_root SongZhang.cube_root

end LogRank
