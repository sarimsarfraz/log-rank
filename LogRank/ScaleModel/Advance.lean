module
public import LogRank.ScaleModel.Tape
public import LogRank.ScaleModel.ReplaceSpec
public import LogRank.ScaleAffine.Statement

/-! Semantic interface for the induction that lowers the active dimension by one. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleAffine
namespace Step

/-- The active word and every recorded map can be tested on an arbitrary future law.
The newly introduced covariance stays fixed throughout these comparisons. -/
def Compares (b : Step) {X Z : Type} [Fintype X] [Fintype Z] (ν : Law X)
    (T : Tape X Z b.p) (f g r : X → Z → ℝ)
    (C : Chart X Z b.p) {Γ : Mat C.H} (hp : Γ.PosSemidef) : Prop :=
  ∀ {ρ : Law X} {W : Type} [Fintype W] {δ : ℝ},
    Shift ν ρ (b.s.K^(b.rate-10*b.gap)) → 0 ≤ δ →
    ∀ (guard : Guard T.Labels C.H Z) (P : Formal T.Labels C.H W Z),
      comparison guard ρ ⟨f,g,C.map,T.recorded r⟩ P b.m .F δ →
      comparison guard ρ ⟨f,g,C.map,T.recorded r⟩ (gaussian P hp b.B₀) b.m .G
        (wordLoss b.m b.B₁*(δ+b.η))

end Step

def Advance : Prop :=
  ∀ {b : Step} {w : Work}, NumericStep replacementCheck b w →
    ∀ {X Z : Type} [Fintype X] [Fintype Z] {μ : Law X} (T : Tape X Z b.p)
      (f r : X → Z → ℝ), (Fintype.card Z:ℝ) ≤ b.z → Fintype.card T.D ≤ b.n →
      (∀ i, (T.entry i).Valid μ b.d b.start.P b.start.S b.M) →
      Expressed μ b.p r b.d 1 b.start.P b.start.S → Bdd μ r 1 →
      Expressed μ b.p f b.d b.e b.start.P b.start.S → Bdd μ f b.start.B →
      ∃ (ν : Law X) (g : X → Z → ℝ) (C : Chart X Z b.p)
        (Γ : Mat C.H) (hp : Γ.PosSemidef),
        Shift μ ν (b.s.K^(b.rate+2*b.gap)) ∧
        Expressed ν b.p g (b.finish.W*b.l) (b.finish.W*b.t) b.finish.P b.finish.S ∧
        Bdd ν g b.finish.B ∧ (Fintype.card C.H:ℝ) ≤ b.z ∧
        C.Valid ν b.d b.start.P b.start.S b.M ∧ b.Compares ν T f g r C hp

end LogRank.ScaleModel
