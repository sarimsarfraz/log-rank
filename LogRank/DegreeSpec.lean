module
public import LogRank.TwoThirdsSpec
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# A rank-dependent test on composition factors

A very large composition factor only enters the test if it admits
a faithful unitary representation in degree at most the square of
the input rank. No restriction is imposed on alternating factors.
-/
@[expose] public section
noncomputable section
namespace LogRank
open Real
open scoped Classical Matrix

def OnFactors (G : Type) [Group G] (P : ∀ S : Type, [Group S] → Prop) : Prop :=
  ∀ H : Subgroup G, H.IsSubnormal →
    ∀ (S : Type) [Group S] [IsSimpleGroup S], ¬ IsMulCommutative S →
      ∀ p : H →* S, Function.Surjective p → P S

def AlternatingFactor (S : Type) [Group S] : Prop :=
  ∃ m : ℕ, Nonempty (S ≃* alternatingGroup (Fin m))

def DegreeTest (r : ℕ) (S : Type) [Group S] : Prop :=
  AlternatingFactor S ∨
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι],
      Fintype.card ι ≤ r^2 →
      ∀ ρ : S →* Matrix ι ι ℂ, Function.Injective ρ → (∀ g, ρ g⁻¹ = (ρ g)ᴴ) →
        log (Nat.card S:ℝ) ≤ (1 + log (2*(r:ℝ)))^40

def QuadraticDegree (S : Type) [Group S] : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι],
    ∀ ρ : S →* Matrix ι ι ℂ, Function.Injective ρ → (∀ g, ρ g⁻¹ = (ρ g)ᴴ) →
      log (Nat.card S:ℝ) ≤ 10^6 * log (2*(Fintype.card ι:ℝ))^2

def DegreeTwoThirds : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (f : G → Bool),
    OnFactors G (DegreeTest (productMatrix f).rank) →
    ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
      (k:ℝ) ≤ exp (10^23 * log (2*((productMatrix f).rank:ℝ))^(2/3:ℝ))

def QuadraticOrAlt (S : Type) [Group S] := AlternatingFactor S ∨ QuadraticDegree S

def QuadraticFactorTwoThirds : Prop :=
  ∀ (G : Type) [Group G] [Fintype G],
    OnFactors G QuadraticOrAlt →
    ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
      (k:ℝ) ≤ exp (10^23 * log (2*((productMatrix f).rank:ℝ))^(2/3:ℝ))

end LogRank
