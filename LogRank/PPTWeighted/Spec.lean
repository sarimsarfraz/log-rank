module
public import LogRank.PPTUniversal

/-!
# Second-moment tests with prescribed marginals
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]

/-- A squared action bound for every assemblage with the specified mean. -/
def Moment (μ : Law X) (ρ : X → State I) (M : Mat J) (W : Mat (I × J)) (B : ℝ) :=
  ∀ γ : X → State J, (mean μ γ).A = M →
    μ.E (fun x => score (W * W) (ρ x) (γ x)) ≤ B^2

/-- The partial transpose uses the transposed mean even when the two test matrices agree. -/
def Directional (μ : Law X) (ρ : X → State I) (σ : X → State J)
    (T : Mat (I × J)) (B : ℝ) :=
  T.IsHermitian ∧ 0 ≤ B ∧ Moment μ ρ (mean μ σ).A T B ∧
    Moment μ ρ (mean μ σ).Aᵀ (pt T) B

/-- The same coupling works for all second encoders and all directional tests. -/
def DirectionalUniversal : Prop :=
  ∀ {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (μ : Law X) (ρ : X → State I) (m : ℕ), 1 ≤ m →
    ∃ p : Law (X × X), Coupling μ p ∧
      info μ p ≤ ((m:ℝ)-1)/2 * holevo μ ρ ∧
      ∀ {J : Type} [Fintype J] [DecidableEq J] (σ : X → State J)
        (T : Mat (I × J)) (B : ℝ), Directional μ ρ σ T B →
        |μ.E (fun x => score T (ρ x) (σ x)) -
          p.E (fun z => score T (ρ z.1) (σ z.2))| ≤ B * √(2 * holevo μ σ / m)

end LogRank.PPT
