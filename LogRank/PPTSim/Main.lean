module
public import LogRank.PPTSim.Protocols
public import LogRank.PPTSim.Monotone

/-! General ordered tests and exact deterministic one-way simulation. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sim
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


theorem total (hp : ProductBound) : Simulation ∧ OneWay :=
  ⟨simulation hp,one_way hp⟩

end LogRank.PPT.Sim
