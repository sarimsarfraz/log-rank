module
public import LogRank.SongZhang.Covariance

/-! Final conversion of posterior risks to a monochromatic rectangle. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

def Last : Prop :=
  ∀ {X Y Z ι : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype ι]
    (μ p : Law X) (ν : Law Y) (s : X → ι → ℝ) (v : Y → ι → ℝ) (o : Obs ν Z)
    (G : X → Prop),
    0 < Fintype.card ι → p.AC μ → (∀ x y, (s x ⬝ᵥ v y)^2 = 1) → 1/2 ≤ p.prob G →
    (∀ i, G i → o.risk (fun y => s i ⬝ᵥ v y) ≤ 1/(64*(Fintype.card ι:ℝ))) →
    ∃ (A : X → Prop) (B : Y → Prop) (c : ℝ),
      (∀ x y, A x → B y → s x ⬝ᵥ v y = c) ∧
      exp (-(100*(1 + p.KL μ + o.cost))) ≤ μ.prob A * ν.prob B

end LogRank.SongZhang.Gram
