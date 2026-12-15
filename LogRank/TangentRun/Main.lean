module
public import LogRank.TangentRun.Iterate
public import LogRank.TangentBudget.Main
public import LogRank.TangentBalance.Main
public import LogRank.TangentBridge.Main

/-! From the coarse test search to a uniform saving in the logarithmic exponent. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open TangentCoarse (Search)
open TangentBalance (Exclude Rectangles)

def SearchTheorem : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∃ L B H : ℕ, Search C L B H

/-- Excluding the second alternative of the balance dichotomy. -/
theorem exclusion (h : SearchTheorem) {C₀ : ℝ} (hc : 1 ≤ C₀) (L₀ : ℕ) :
    ∃ N, Exclude C₀ L₀ N := by
  obtain ⟨C,hC,L,B,H,hs⟩ := h
  obtain ⟨J,hreg⟩ := ScaleTransfer.regularization
  obtain ⟨N,hn⟩ := TangentBudget.choices hc hC L₀ L B H J
  refine ⟨N,?_⟩
  intro X Y V _ _ _ _ μ v ν t P K D hk hd hN hi
  obtain ⟨p,hp⟩ := hn hk hd hN
  exact impossible hp hk hreg hi hs

theorem rectangles (h : SearchTheorem) : ∃ N, Rectangles N :=
  TangentBalance.rectangles fun _ hc L _ => exclusion h hc L

theorem conditional (h : SearchTheorem) : TangentBound :=
  TangentBridge.bound (rectangles h)

end LogRank.TangentRun
