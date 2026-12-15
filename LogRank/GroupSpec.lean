module

public import LogRank.ProductSpec
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Communication on a finite group

The unit character norm is the usual test for irreducibility. An active
matrix representation has a nonzero entry in its Fourier transform.
Only vanishing matters, so the normalization of that transform is omitted.
-/
@[expose] public section
noncomputable section
open scoped Matrix ComplexConjugate Classical
namespace LogRank

variable {G : Type} [Group G] [Fintype G]

def activeImageSizes (f : G → Bool) : Set ℕ :=
  {n | ∃ d : ℕ, 0 < d ∧ ∃ ρ : G →* Matrix (Fin d) (Fin d) ℂ,
    (∀ g, ρ g⁻¹ = (ρ g)ᴴ) ∧
    (∑ g, (ρ g).trace * conj (ρ g).trace) = (Fintype.card G : ℂ) ∧
    (∃ i j, (∑ g, (sign (f g) : ℂ) * conj (ρ g i j)) ≠ 0) ∧
    n = Nat.card (Set.range ρ)}

/-- The set of active sizes is nonempty and bounded by the group order. -/
def imageParameter (f : G → Bool) : ℝ :=
  1 + Real.log (sSup (activeImageSizes f) : ℕ) / Real.log 2

def FiniteGroupBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type) [Group G] [Fintype G] (f : G → Bool),
    ∃ k : ℕ, Protocol (fun x y => f (x * y)) k ∧
      (k : ℝ) ≤ C * imageParameter f ^ 2 * ((productMatrix f).rank : ℝ) ^ ε

end LogRank
