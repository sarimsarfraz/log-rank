module
public import LogRank.PPTSpec

/-!
# One symmetric coupling for every second quantum encoder

The first result chooses the probability table before the dimension,
states and test of the second encoder are specified. The second result
chooses the integer parameter after seeing the second encoder.
-/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Real
open scoped Classical

def Universal : Prop :=
  ∀ {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (μ : Law X) (ρ : X → State I) (m : ℕ), 1 ≤ m →
    ∃ p : Law (X × X), Coupling μ p ∧
      info μ p ≤ ((m:ℝ)-1)/2 * holevo μ ρ ∧
      ∀ {J : Type} [Fintype J] [DecidableEq J] (σ : X → State J)
        (T : Mat (I × J)), Test T →
        |μ.E (fun x => score T (ρ x) (σ x)) -
          p.E (fun z => score T (ρ z.1) (σ z.2))| ≤ √(2 * holevo μ σ / m)

def ProductBound : Prop :=
  ∀ {X I J : Type} [Fintype X] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (μ : Law X) (ρ : X → State I) (σ : X → State J) (ε : ℝ), 0 < ε →
    ∃ p : Law (X × X), Coupling μ p ∧
      info μ p ≤ holevo μ ρ * holevo μ σ / ε^2 ∧
      ∀ T : Mat (I × J), Test T →
        |μ.E (fun x => score T (ρ x) (σ x)) -
          p.E (fun z => score T (ρ z.1) (σ z.2))| ≤ ε

end LogRank.PPT
