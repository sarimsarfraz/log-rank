module
public import LogRank.TangentOptimize.Approximate

/-! Simultaneous pointwise preparation of all the exact tests. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


namespace Batch
variable {n : ℕ} {K D M δ α σ : ℝ} (p : Batch K D M δ α σ n)
include p
local notation "N" => prepSize K D M δ
local notation "P" => programCost M δ

lemma prepare (hr : Regularization n) {I : Type} [Fintype I]
    {Y : I → Type} [∀ i, Fintype (Y i)] (z : ∀ i, X → U × Y i → ℝ)
    (hu : 0 < Fintype.card U) (hU : (Fintype.card U : ℝ) ≤ K^(5*D))
    (hI : (Fintype.card I : ℝ) ≤ M)
    (hY : ∀ i, (Fintype.card (Y i) : ℝ) ≤ K^(5*D))
    (hz : ∀ i, Certificate μ (z i) K M) :
    ∃ ν : Law X, Change μ ν (K^(α+σ)) ∧
      ∀ i, Almost ν (z i) (testBound K D M δ (threshold n)) δ := by
  let t (i : I) := Classical.choice ((hz i).witness p.positive p.accuracy)
  obtain ⟨ν,hν,h⟩ := p.regular hr hI (S := fun i => (t i).S)
    (fun i => (t i).s) (fun i => (t i).dim)
  choose C hc he using
    (fun i => p.approximate hu hU (hY i) (t i) hν.ac (h i).1 (h i).2)
  obtain ⟨η,hη,hh⟩ := simultaneous
    (fun i x => vnorm ((t i).approx x - C i *ᵥ (t i).approx x))
    (half_pos p.positive) he (p.mass hI)
  refine ⟨η,(hν.trans hη).mono p.margin.half_cost,fun i => ⟨C i,hc i,?_⟩⟩
  exact fun x hx => (t i).transfer (hc i).1 ((hν.trans hη).ac x hx) (hh i x hx)

end Batch

theorem prepare_of_regular {n : ℕ} (hr : Regularization n) : Prepare (threshold n) := by
  intro X U I _ _ _ Y _ μ z K D M δ α σ hK hD hM hδ hδ' hα hα' hσ hσ' hlarge
  have p : Batch K D M δ α σ n := ⟨hK,hD,hM,hδ,hδ',hα,hα',hσ,hσ',hlarge⟩
  exact p.prepare hr z

end LogRank.TangentOptimize
