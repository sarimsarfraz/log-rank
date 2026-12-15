module

public import LogRank.MarkedPoly.Spec

/-!
# Short lists of pair labels for matrix tests
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}

/-- Cancellation on a short list, before applying the joint tests. -/
structure Book (μ : Law (Key P)) (u : Key P → G → ℂ) (D : ℕ) (L : ℝ)
    (B : Key P → Finset (Key P × Key P)) : Prop where
  good : ∀ h, ∀ l ∈ B h, l.1 + l.2 = h ∧ h ≠ bad ∧ 0 < μ l.1 ∧ 0 < μ l.2
  card : ∀ h, ((B h).card:ℝ) ≤ exp (D:ℝ)
  miss : (μ.pair μ).prob (fun l => l ∉ B (l.1+l.2)) ≤ exp (-5*L)
  cancel : (∑ h, energy (∑ l ∈ B h,
    (√(μ l.1 * μ l.2):ℂ) • (u l.1 * u l.2))) ≤ exp (-100*(D:ℝ))

end LogRank.MarkedPoly
