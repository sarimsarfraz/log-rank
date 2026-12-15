module
public import LogRank.PPTAppend.Main
public import LogRank.PPTSeek.Main
public import LogRank.PPTLimit.Main
public import LogRank.PPTLimit.Product
public import LogRank.PPTSim.Main
public import LogRank.PPTEquality.Main

/-!
# A common probability table for all partial-transpose tests

The table may be chosen before the second encoder. Its information
cost is linear in the Holevo information of the first encoder. The
test error uses only the information of the second encoder and m.
-/
@[expose] public section
namespace LogRank.PPT

theorem positive_universal : PositiveUniversal :=
  positive_of_append Block.append_statement

theorem universal : Universal :=
  limit_universal positive_universal

theorem product_bound : ProductBound :=
  product_of_universal universal

theorem coupling : CouplingTheorem :=
  coupling_of_product product_bound

theorem simulation : Simulation :=
  Sim.simulation product_bound

theorem one_way : Sim.OneWay :=
  Sim.one_way product_bound

theorem equality : Equality :=
  EqComm.equality product_bound

theorem equality_matching : EqComm.Lower ∧ EqComm.Upper :=
  EqComm.matching product_bound

end LogRank.PPT
