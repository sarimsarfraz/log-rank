module

public import LogRank.TangentResidual.Criterion
public import LogRank.TangentAlgebra.Main

/-!
# A relative centered residual under a fixed square test
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentResidual
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function TangentAlgebra

/-- The threshold only depends on the degree and the relative comparison
factor. In particular it is uniform over the number of labels. -/
theorem criterion : Criterion := criterion_of_one_sided TangentAlgebra.one_sided

/-- A self-adjoint square test suffices to detect a large residual. -/
theorem projected : Projected := projected_of_criterion criterion

#print axioms criterion
#print axioms projected

end LogRank.TangentResidual

