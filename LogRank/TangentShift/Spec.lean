module
public import LogRank.ScaleModel.Observable
public import LogRank.ScaleModel.Regular
public import LogRank.ScaleNuclear.Basic

/-! Stability under bounded changes of likelihood. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentShift
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleTransfer ScaleAlgebra ScaleNuclear CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

def NuclearChange : Prop :=
  ∀ {X V : Type} [Fintype X] [Fintype V] {μ ν : Law X}
    {K a σ : ℝ} {v : X → V → ℝ}, 2 ≤ K → 0 < σ → σ ≤ a → a ≤ 1 →
    10^6/σ ≤ log K → Scalar μ K a v → Bdd μ v 1 → Change μ ν (K^(a-σ)) →
    nuclear (second ν v - second μ v) ≤ 2*K^(-σ/3)

def EntropyChange : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {ρ η : State I} {t : ℝ},
    nuclear (ρ.A - η.A) ≤ t → 0 ≤ t → t ≤ 1 →
    |ρ.H - η.H| ≤ 4 + 4*t*log (Fintype.card I : ℝ)

def NormalizedScalar : Prop :=
  ∀ {X V U : Type} [Fintype X] [Fintype V] [Fintype U] {μ ν : Law X}
    {K a σ : ℝ} {v : X → V → ℝ} {A : Matrix U V ℝ} {z : X → U → ℝ},
    2 ≤ K → 0 < σ → σ ≤ a → a ≤ 1 → 10^6/σ ≤ log K →
    Scalar μ K a v → Bdd μ v 1 → Change μ ν 1 → Op A 1 →
    (∀ x, 0 < ν x → K^(-σ/20) ≤ vnorm (A *ᵥ v x)) →
    (∀ x, 0 < ν x → z x = (vnorm (A *ᵥ v x))⁻¹ • (A *ᵥ v x)) →
    Scalar ν K (a-σ) z

end LogRank.TangentShift
