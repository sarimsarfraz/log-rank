module

public import LogRank.TangentResidual.Spec
public import LogRank.ScaleBalance.Rectangle

/-!
# Initial data for the tangent iteration
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBalance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra ScaleTransfer TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V] [DecidableEq V]

/-- The first law is fixed. The second law may change before the first block.
One coefficient in the relative estimate works at every permitted precision. -/
structure Initial (μ : Law Y) (s : Y → V → ℝ) (ν : Law X) (t : X → V → ℝ)
    (P : Mat (V × V)) (K C : ℝ) (D L : ℕ) : Prop where
  dim : (Fintype.card V : ℝ) ≤ K^D
  s_bound : ∀ y, vnorm (s y) ≤ 2
  t_bound : ∀ x, vnorm (t x) ≤ 2
  trace : (second μ s).trace ≤ 4
  relative : ∀ η : ℝ, 0 < η → η ≤ 1 → (2+(D:ℝ)+log (2/η))^L ≤ log K →
    Relative μ s (exp (C*((D:ℝ)+1))) η
  symm : Pᵀ = P
  idem : P * P = P
  small : Small P
  vanish : ∀ x, P *ᵥ prodVec (t x) (t x) = 0
  mass : fnorm (doubleSample μ s) ≤ 9
  residual : fnorm (doubleSample μ s - doubleSample μ s * P) ≤ K^(-(1/16:ℝ))
  lower : ∀ ρ, Change ν ρ (K^(1/4:ℝ)) → 1/2 ≤ nuclear (sample ρ t * thetaRoot μ s)

/-- The exclusion step uses only the two laws and the two vector fields. -/
def Exclude (C : ℝ) (L N : ℕ) : Prop :=
  ∀ {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V] [DecidableEq V]
      {μ : Law Y} {s : Y → V → ℝ} {ν : Law X} {t : X → V → ℝ}
      {P : Mat (V × V)} {K : ℝ} {D : ℕ},
    2 ≤ K → 2 ≤ D → (2+(D:ℝ))^N ≤ log K → Initial μ s ν t P K C D L → False

/-- A monochromatic rectangle for every pair of marginals. -/
def Rectangles (N : ℕ) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] {M : Matrix X Y ℝ} {K R : ℝ} {D : ℕ},
    2 ≤ K → 2 ≤ D → (2+(D:ℝ))^N ≤ log K → R ≤ K^D →
    (∀ x y, (M x y)^2 = 1) → (M.rank : ℝ) ≤ R → ∀ (p₀ : Law X) (q₀ : Law Y),
    SongZhang.Bridge.Large M p₀ q₀ (ScaleBalance.charge K R + 4)

/-- A physical row stored in degree zero with the remaining coefficients zero. -/
def initialRow (W : Type) (n : ℕ) (v : V → ℝ) : Matrix (Graded W n) V ℝ :=
  Matrix.of fun i j => if i.1 = 0 then v j else 0

end LogRank.TangentBalance
