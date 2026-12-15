module

public import LogRank.TangentBalance.Reduction
public import LogRank.ScaleCuts.Consequences
public import LogRank.ScaleTransfer.Transfer

/-!
# From the initial tangent obstruction to large monochromatic rectangles
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBalance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra ScaleTransfer TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

/-- The only missing input for a rectangle at a polynomial log threshold
is the impossibility of the fixed-side data against a possible initial row. -/
theorem rectangles (h : ∀ C : ℝ, 1 ≤ C → ∀ L : ℕ, 1 ≤ L → ∃ N, Exclude C L N) :
    ∃ N, Rectangles N := by
  obtain ⟨_,_,_,C,hC,L,_,hl⟩ := ScaleTransfer.transfer
  obtain ⟨c,J,hc,hJ,hp⟩ := ScaleCuts.pencils hl (by linarith)
  obtain ⟨G,hg⟩ := ScaleTransfer.regularization
  obtain ⟨N,hx⟩ := h (32*c) (by linarith) (3*J) (by omega)
  exact ⟨N+3*G+6,reduction hg (hp le_rfl le_rfl).2.2.1 hc hx⟩

#print axioms Initial.start
#print axioms prepare
#print axioms rectangles

end LogRank.TangentBalance
