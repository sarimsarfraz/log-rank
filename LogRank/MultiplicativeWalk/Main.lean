module

public import LogRank.MultiplicativeWalk.Root
public import LogRank.SongZhang

/-!
# Protocol cost exponents for both multiplicative path hypotheses
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

theorem adaptive_root_bound : AdaptiveRootBound := adaptive_root_of_cube SongZhang.cube_root

theorem root_bound : RootBound := root_of_cube SongZhang.cube_root

#print axioms adaptive_root_bound
#print axioms root_bound

end LogRank.MultiplicativeWalk
