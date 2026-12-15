module
public import LogRank.SectionSpec
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Transfer from a finite-group parametrization

The hypothesis concerns arbitrary faithful unitary actions, with no
reference to sign functions or protocols. A single dimension bound applies
to the span of all entries and their left translates together.
-/

@[expose] public section
noncomputable section
namespace LogRank
open Real
open scoped Classical Matrix

def PolynomialCharts : Prop :=
  ∃ C : ℕ, ∀ (P ι : Type) [Group P] [Fintype P] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : P →* Matrix ι ι ℂ), Function.Injective ρ → (∀ g, ρ g⁻¹ = (ρ g)ᴴ) →
    let r := Fintype.card ι
    ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype Γ) (a : Γ → P)
      (W : Submodule ℂ (Γ → ℂ)), Function.Surjective a ∧
      Sections.Small Γ ((1 + log (2*(r:ℝ)))^C) ∧
      (∀ (s : Γ) (i j : ι), (fun t => ρ (a (s*t)) i j) ∈ W) ∧
      Module.finrank ℂ W ≤ (2*r)^C

def FiniteGroupTwoThirds : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : Type) [Group G] [Fintype G] (f : G → Bool),
    ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
      (k:ℝ) ≤ exp (C * log (2*((productMatrix f).rank:ℝ))^(2/3:ℝ))

end LogRank
