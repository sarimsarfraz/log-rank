module
public import LogRank.PPTSites.Tensor
public import LogRank.PPTSites.Permutations
public import LogRank.PPTSites.Symmetrize

/-! Finite groups of quantum sites and their product hulls. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


end LogRank.PPT
