module

public import LogRank.OrderedAlgebraic.VarietySpec
public import Mathlib.Data.Sym.Basic

/-!
# Conventional monomial matrix version of the lifted path theorem
-/

@[expose] public section
noncomputable section
namespace LogRank.OrderedAlgebraic
open LogRank.Ordered Finset
open scoped Classical

/-- The row indexed by α contains the monomial whose variables are the
entries of α, with `none` denoting the constant 1. Multisets keep repeats. -/
def table {X Y ι : Type} (s : ℕ → X → Y → ι → ℝ) (t m : ℕ) (x : X) (y : Y) :
    Matrix (Sym (Option ι) t) (Fin (m+1)) ℝ :=
  Matrix.of fun α j => (α.val.map (fun a => a.elim 1 (s j x y))).prod

/-- Ordered sums in ordinary finite real coordinates. The rank is the
dimension spanned by the usual monomial columns of degree through t. -/
def LiftedSums : Prop :=
  ∃ C : ℕ, ∀ {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
    (m c k t : ℕ) (s : ℕ → X → Y → ι → ℝ), 0 < t → (∀ x y, s 0 x y = 0) →
    VectorSteps s m c → (∀ x y, (table s t m x y).rank ≤ k) → OnVariety s t m →
    BobProtocol (s m) ((C*(Nat.clog 2 (2+m)+c)^3)^(k-1))

end LogRank.OrderedAlgebraic
