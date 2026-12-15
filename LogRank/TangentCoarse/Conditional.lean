module
public import LogRank.TangentCoarse.Calibration
public import LogRank.TangentQuantum.Main
public import LogRank.ScaleTransfer.Regularization

/-!
# Search with the inverse and optimizer inputs separated
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentArity TangentOptimize

theorem search_from
    (hi : ∃ B H A : ℕ, 1 ≤ B ∧ 1 ≤ H ∧ 1 ≤ A ∧ Inverse B H A ∧ SmallInverse B H A)
    (ho : ∃ n : ℕ, 1 ≤ n ∧ Optimize n ∧ Prepare n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ L B H : ℕ, Search C L B H := by
  obtain ⟨B,H,A,hB,_,hA,_,inv⟩ := hi
  obtain ⟨N,_,opt,prep⟩ := ho
  obtain ⟨G,reg⟩ := ScaleTransfer.regularization
  obtain ⟨C,L,hC,_,tan,_⟩ := TangentQuantum.quantum
  obtain ⟨B',H',h⟩ := calibrated_search
    ⟨B,H,A,N,G,C,L,hB,hA,hC,inv,opt,prep,reg,tan⟩
  exact ⟨C,hC,L,B',H',h⟩

end LogRank.TangentCoarse

