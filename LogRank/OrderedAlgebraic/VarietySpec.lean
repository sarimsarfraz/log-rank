module

public import LogRank.OrderedAlgebraic.Spec
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Ordered sums on arbitrary line-free real polynomial zero sets
-/

@[expose] public section
noncomputable section
namespace LogRank.OrderedAlgebraic
open LogRank.Ordered Finset
open scoped Classical

/-- Each input pair may use a different common zero set of polynomials of
total degree at most t. The entire set must contain no affine line. -/
def OnVariety {X Y ι : Type} (s : ℕ → X → Y → ι → ℝ) (t m : ℕ) : Prop :=
  ∀ x y, ∃ P : Set (MvPolynomial ι ℝ),
    (∀ p ∈ P, p.totalDegree ≤ t ∧ ∀ j ≤ m, MvPolynomial.eval (s j x y) p = 0) ∧
    ∀ z v : ι → ℝ, (∀ a : ℝ, ∀ p ∈ P, MvPolynomial.eval (z + a • v) p = 0) → v = 0

/-- The exponent only depends on the dimension and degree. -/
def VarietySums : Prop :=
  ∃ C : ℕ, ∀ {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
    (m c t : ℕ) (s : ℕ → X → Y → ι → ℝ), 0 < t → (∀ x y, s 0 x y = 0) →
    VectorSteps s m c → OnVariety s t m →
    BobProtocol (s m) ((C*(Nat.clog 2 (2+m)+c)^3)^((Fintype.card ι+t).choose t - 2))

end LogRank.OrderedAlgebraic
