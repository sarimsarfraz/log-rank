module
public import LogRank.PPTUniversal

/-!
# Universal coupling on strictly positive data
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

def PositiveUniversal : Prop :=
  ∀ {X I : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    (μ : Law X) (ρ : X → State I) (m : ℕ), 1 ≤ m →
    (∀ x, 0 < μ x) → (∀ x, (ρ x).A.PosDef) → ∀ δ : ℝ, 0 < δ →
    ∃ p : Law (X × X), Coupling μ p ∧
      info μ p ≤ ((m:ℝ)-1)/2 * holevo μ ρ + δ ∧
      ∀ {J : Type} [Fintype J] [DecidableEq J] (σ : X → State J),
        (∀ x, (σ x).A.PosDef) → ∀ T : Mat (I × J), Test T →
        |μ.E (fun x => score T (ρ x) (σ x)) -
          p.E (fun z => score T (ρ z.1) (σ z.2))| ≤ √(2 * holevo μ σ / m)

end LogRank.PPT

