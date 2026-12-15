module
public import LogRank.PPTWeighted.Main

/-!
# A common table for directional tests and first variations of second encoders
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]

def linearScore (T : Mat (I × J)) (ρ : State I) (H : Mat J) : ℝ :=
  (T * (ρ.A ⊗ₖ H)).trace.re

def matrixMean (μ : Law X) (H : X → Mat J) : Mat J := ∑ x, μ x • H x

/-- For perturbations commuting with τ this is twice the second-order entropy coefficient. -/
def variance [DecidableEq J] (μ : Law X) (τ : State J) (H : X → Mat J) : ℝ :=
  μ.E fun x => (τ.A⁻¹ * (H x - matrixMean μ H)^2).trace.re

def Independent (ρ : State I) (τ : State J) (T : Mat (I × J)) (B : ℝ) : Prop :=
  T.IsHermitian ∧ 0 ≤ B ∧ score (T*T) ρ τ ≤ B^2 ∧
    score (pt T * pt T) ρ (Weighted.trState τ) ≤ B^2

/-- The second line tests arbitrary first variations at a faithful reference
state. No simultaneous diagonalization of the variations is required. -/
def LinearUniversal : Prop :=
  ∀ {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (μ : Law X) (ρ : X → State I) (m : ℕ), 1 ≤ m →
    ∃ p : Law (X × X), Coupling μ p ∧
      info μ p ≤ ((m:ℝ)-1)/2 * holevo μ ρ ∧
      (∀ {J : Type} [Fintype J] [DecidableEq J] (σ : X → State J)
        (T : Mat (I × J)) (B : ℝ), Directional μ ρ σ T B →
        |μ.E (fun x => score T (ρ x) (σ x)) -
          p.E (fun z => score T (ρ z.1) (σ z.2))| ≤ B * √(2 * holevo μ σ / m)) ∧
      ∀ {J : Type} [Fintype J] [DecidableEq J] (τ : State J), τ.A.PosDef →
        ∀ H : X → Mat J, (∀ x, (H x).IsHermitian ∧ (H x).trace = 0) →
        ∀ (T : Mat (I × J)) (B : ℝ), Independent (mean μ ρ) τ T B →
        |μ.E (fun x => linearScore T (ρ x) (H x)) -
          p.E (fun z => linearScore T (ρ z.1) (H z.2))| ≤ B * √(variance μ τ H / m)

end LogRank.PPT
