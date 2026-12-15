module
public import LogRank.TangentQuantum.Assemble
public import LogRank.TangentQuantum.Rotations
public import LogRank.ScalePrice.Complete

/-! Existence of the uniform tangent and arbitrary programmed rotations. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


theorem tangent {C : ℝ} {n : ℕ} (hc : 1 ≤ C) (hop : Operator C n) :
    Tangent (2*C) (level n) := by
  intro X U P _ _ _ μ u p K D e σ b T δ m hk hd he he' hσ _ hb ht hδ hδ' hm hbm hsize h
  have hm' : 1 ≤ m := Nat.one_le_cast.mp ((one_le_pow₀ hb).trans hbm)
  have hh : Budget K D e σ b T δ m n :=
    ⟨⟨hk,hd,he,he',hm',ht,hδ,hδ'⟩,hσ,hb,hbm,hm,hsize⟩
  exact hh.produce hc hop u p h

theorem quantum : ∃ (C : ℝ) (L : ℕ), 1 ≤ C ∧ 1 ≤ L ∧ Tangent C L ∧ Rotations L := by
  obtain ⟨_,C,n,_,_,hc,_,_,_,hop,_⟩ := ScaleCuts.all_estimates
  exact ⟨2*C,level n,by linarith,le_trans (by decide) (level_large n),tangent hc hop,
    rotations (level_large n)⟩

end LogRank.TangentQuantum
