module

public import LogRank.ScaleAlgebra.Graded
public import LogRank.ScaleTransfer.Spec
public import LogRank.CubeJets.Polar

/-!
# A polynomial moment model for one field and its tensor square

The two Grams use the same coefficient matrix. The square on coefficients
uses the symmetrized, factorial-weighted product in the graded algebra.
-/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel

open Entropy SongZhang CubeJets Matrix Real ScaleTransfer ScaleAlgebra
open scoped Classical Matrix

/-- The two comparisons used for the sign-matrix application. -/
def Model (α C : ℝ) : Prop :=
  ∀ {X V : Type} [Fintype X] [Fintype V] {n : ℕ} {K δ : ℝ},
    9 ≤ n → 2 ≤ K → 0 < δ → δ < 1 →
    exp (C * (log (2+n:ℝ))^2) * (2 + log (2/δ))^C ≤ log K →
    (Fintype.card V : ℝ) ≤ (K^α)^n →
    ∀ (μ : Law X) (v : X → V → ℝ), (∀ x, 0 < μ x → vnorm (v x) ≤ 1) →
      ∃ (ν : Law X) (W : Type) (_ : Fintype W) (A : Matrix (Graded W n) V ℝ),
        Change μ ν (K^(1/4:ℝ)) ∧ ScaleAlgebra.Symmetric A ∧
        nuclear (second ν v - Aᵀ * A) ≤ δ ∧
        nuclear (second ν (fun x => prodVec (v x) (v x)) -
          (square A)ᵀ * square A) ≤ δ

end LogRank.ScaleModel
