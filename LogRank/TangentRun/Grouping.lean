module
public import LogRank.TangentRun.Arity
public import LogRank.TangentFinish.Main

/-! The only remaining premise here is a single fixed-anchor estimate. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

theorem of_grouping (h : TangentArity.Cut.Grouping) : TangentBound :=
  of_arity (TangentArity.inverse_of_grouping h)
end LogRank.TangentRun
