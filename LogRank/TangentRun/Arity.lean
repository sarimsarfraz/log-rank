module
public import LogRank.TangentRun.Main
public import LogRank.TangentCoarse.Conditional
public import LogRank.TangentOptimize.Main

/-! Reduction of the unrestricted statement to the two arity conclusions. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open TangentArity (Inverse SmallInverse)

/-- The two arity conclusions have common constants. -/
def ArityTheorem : Prop :=
  ∃ B H A : ℕ, 1 ≤ B ∧ 1 ≤ H ∧ 1 ≤ A ∧ Inverse B H A ∧ SmallInverse B H A

theorem of_arity (h : ArityTheorem) : TangentBound :=
  conditional (TangentCoarse.search_from h TangentOptimize.optimize)

end LogRank.TangentRun
