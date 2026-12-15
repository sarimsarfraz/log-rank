module
public import LogRank.TangentOptimize.Optimize
public import LogRank.TangentOptimize.Prepare
public import LogRank.ScaleTransfer.Regularization

/-! Uniform pointwise optimization and preparation of transported tests. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


theorem optimize : ∃ n : ℕ, 1 ≤ n ∧ Optimize n ∧ Prepare n := by
  obtain ⟨n,hr⟩ := ScaleTransfer.regularization
  exact ⟨threshold n,by unfold threshold; omega,optimize_of_regular hr,prepare_of_regular hr⟩

end LogRank.TangentOptimize
