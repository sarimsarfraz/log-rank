module

public import LogRank.ScaleTransfer.Selection
public import LogRank.ScaleTransfer.Regularization
public import LogRank.ScaleSample.Parameters
public import LogRank.ScaleBundle.Specialize

/-!
# Transfer for a finite gauge and a product output

The linear variant uses a one-factor output and the interchanged
readout. Both estimates have the same absolute constants and the same
polynomial threshold on the logarithm of the size parameter.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


namespace Coord

theorem specialize_product {c C : ℝ} {L : ℕ}
    (p : ParameterChoice selectionPower c C L) (h : Fixed) : Transfer c C L := by
  intro X V U I _ _ _ _ W _ K D R e ξ τ hk hd hr he he' hx hx' ht ht' hl
    hv hu _ μ A N M v y w hA hN hM hs
  obtain ⟨F,d,S,J,u,r,hS,hend,hd'⟩ := p.1 hk hd hr he he' hx hx' ht ht' hl
  have ho : Operators M N A K D R S :=
    ⟨hv,hu,hN.1.trans hS,hM.1.trans hS,hA,hN.2,hM.2⟩
  obtain ⟨b,hb,hm⟩ := h (μ := μ) (v := v) (y := y) (w := w) r ho (Or.inl hend) hs
  refine ⟨b,hb,hm.trans_le (μ.prob_mono fun x htest => ?_)⟩
  unfold Pass Tests at htest
  push Not at htest
  obtain ⟨z,hz,hz'⟩ := htest
  exact ⟨z,hz,hd'.trans_lt hz'⟩

end Coord

/-- Fix one admissible second input. The product-output estimate loses
an arbitrarily small power of the signal-to-operator ratio. The Hilbert
estimate has no such power loss. -/
theorem transfer :
    ∃ c : ℝ, 0 < c ∧ c < 1/1000 ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∃ L : ℕ, Transfer c C L ∧ LinearTransfer C L := by
  obtain ⟨c,hc,hc',C,hC,L,hL⟩ := Coord.parameter_choice Coord.selectionPower
  exact ⟨c,hc,hc',C,hC,L,Coord.specialize_product hL Coord.fixed,
    Coord.specialize_linear hL Coord.fixed⟩

#print axioms regularization
#print axioms transfer

end LogRank.ScaleTransfer
