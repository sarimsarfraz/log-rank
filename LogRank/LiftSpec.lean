module

public import Challenge
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section
namespace LogRank
open scoped Classical

def LiftStep : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G],
    (∀ x : G, x + x = 0) → ∀ (f : G → Bool) (D : ℕ),
    Protocol (fun x y => f (x + y)) D → 2 ≤ sparsity f →
    ∃ B : Finset (AddChar G ℂ),
      (B.card : ℝ) ≤ C * ((D : ℝ) + 1) * Real.log (2 * (sparsity f : ℝ)) ^ 3 ∧
      8 * ((support f).image
        (QuotientAddGroup.mk' (AddSubgroup.closure (B : Set (AddChar G ℂ))))).card ≤
        7 * sparsity f

end LogRank
