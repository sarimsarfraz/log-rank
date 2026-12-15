module
public import LogRank.ScaleModel.Scenario

/-! The comparison needed between the two compressions in a dimension step. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleAffine

/-- After the fit, all further comparisons share one covariance. -/
def ScenarioComparison : Prop :=
  ∀ {b : ReplaceData}, replacementCheck b →
    ∀ {X Z : Type} [Fintype X] [Fintype Z] {T : Tape X Z b.p} {C : Chart X Z b.p}
      {μ : Law X} (D : Scenario T C), D.Valid μ →
      b.a.Orthogonal μ D.r (b.s.K^b.rate) b.ω →
      (∀ ν : Law X, Shift μ ν (b.s.K^b.rate) →
        ∃ Γ : Mat C.H, Γ.PosSemidef ∧ Γ.trace ≤ 5 ∧
          let Δ := Γ - (second ν D.r + moment ν D.r D.w + moment ν D.w D.r)
          Δ.PosSemidef ∧ Δ.trace ≤ 2*b.ω) →
      ∃ (ν : Law X) (Γ : Mat C.H) (hp : Γ.PosSemidef),
        Shift μ ν (b.s.K^b.rate₁) ∧
        ∀ {ρ : Law X} {W : Type} [Fintype W] {δ : ℝ},
          Shift ν ρ (b.s.K^b.late) → 0 ≤ δ →
          ∀ (guard : Guard T.Labels C.H Z) (P : Formal T.Labels C.H W Z),
            comparison guard ρ D.fields P b.m .F δ →
            comparison guard ρ D.fields (gaussian P hp b.B₀) b.m .G
              (wordLoss b.m b.B₁*(δ+b.η))

end LogRank.ScaleModel
