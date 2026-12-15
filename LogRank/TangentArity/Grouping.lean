module
public import LogRank.TangentArity.Preparation
public import LogRank.TangentArity.Gaussian
public import LogRank.TangentArity.Failure

/-! The right-edge estimates for the real component at one fixed anchor. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleTransfer.Coord

def Grouping : Prop :=
  ∀ {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ},
    Budget I m n p A m₀ S k q C D Z L Lr →
    NoProduct u q p (m+1) m₀ A → u.ensemble.Isotropic 2 → Scalar μ k 1 u.v →
    ∀ F : Matrix (Option (Fin m) → I) I ℝ, Ready F S p →
      Usual μ q 10000 (fun x =>
        let w := lift (F *ᵥ u.v x)
        let H := 10^4*√S*Z^2
        Transport.Pure w H ∧ Transport.JetBound w H (S^1000))

end LogRank.TangentArity.Cut
