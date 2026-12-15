module

public import LogRank.ScaleTransfer.FamilyCost

/-! Joint form of the two transfer statements before specializing parameters. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


def Fixed : Prop :=
  ∀ {X H G P : Type} [Fintype X] [Fintype H] [Fintype G] [Fintype P]
    {W : P → Type} [∀ i, Fintype (W i)] {S J u : ℕ}
    {K D R e τ F d : ℝ} {μ : Law X} {Y : Gauge G} {N : Gauge (∀ i, W i)}
    {C : Matrix (∀ i, W i) (H × G) ℝ}
    {v : X → H → ℝ} {y : X → G → ℝ} {w : X → ∀ i, W i → ℝ},
    Regime K D R e τ F d S J u (Fintype.card P) selectionPower →
    Operators N Y C K D R S →
    (R < levelScore τ F (J+1) ∨ Hilbert N Y) →
    (∀ x, 0 < μ x → vnorm (v x) ≤ 1 ∧ Y.adm (y x) ∧ N.adm (product (w x)) ∧
        τ ≤ |product (w x) ⬝ᵥ (C *ᵥ prodVec (v x) (y x))|) →
      ∃ b, Y.adm b ∧ exp (-(K^(e/3))) < μ.prob (fun x => ¬ Pass N C d (v x) b)

end LogRank.ScaleTransfer.Coord
