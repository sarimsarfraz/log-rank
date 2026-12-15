module
public import LogRank.CubePower.Barrier

/-! Rare effects on a concentrated real signal and a large auxiliary program. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}

def exponent (D : ℝ) : ℝ := (10^6 * (D+1))^6

def rate (D : ℝ) : ℝ := 100 / exponent D

def Rare (R Z : State ι) (M α : ℝ) : Prop :=
  ∀ J : Mat ι, Contractive J → (J * Z.A).trace ≤ 1/M → (J * R.A).trace ≤ M^(-α)

/-- The information-bearing label may be shared. Only the first signal
has a concentration hypothesis and the dimension ratio m need not be bounded. -/
def Comparison : Prop :=
  ∀ {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {μ : Law X}
    (a : Signal μ ι) (ψ : Signal μ κ) {D k M : ℝ} {m : ℕ},
    1 ≤ D → 2 ≤ k → 1 ≤ m → exponent D ≤ log k →
    (Fintype.card ι : ℝ) ≤ k^D → (Fintype.card κ : ℝ) ≤ k^(D*m) →
    a.ensemble.Cap 2 1 k → (2*(m:ℝ))^(exponent D) ≤ M → M ≤ k^(4*(D+1)) →
    Rare (a.prod ψ).ensemble.state (a.independent ψ).ensemble.state M (rate D)

def overlap (R Z : State ι) (i j : ι) : ℝ := (R.Uᵀ * Z.U) i j

def tail (R Z : State ι) (L : ℝ) : ℝ :=
  ∑ i, ∑ j, if L * Z.eigen j < R.eigen i then R.eigen i * (overlap R Z i j)^2 else 0

def halfMoment (R Z : State ι) : ℝ :=
  ∑ i, ∑ j, R.eigen i * (overlap R Z i j)^2 * √(R.eigen i / Z.eigen j)

end LogRank.TangentStates
