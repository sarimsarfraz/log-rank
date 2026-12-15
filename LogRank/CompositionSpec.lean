module
public import LogRank.TwoThirdsSpec
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# A bound in terms of simple composition factors

The factors are modeled as simple quotients of subnormal subgroups.
The alternating exception places no upper bound on the number of letters.
No bound on the lengths or orders of the abelian factors is needed.
-/
@[expose] public section
noncomputable section
namespace LogRank
open Real
open scoped Classical

def CompositionBound (G : Type) [Group G] (B : ℝ) : Prop :=
  ∀ H : Subgroup G, H.IsSubnormal →
    ∀ (S : Type) [Group S] [IsSimpleGroup S], ¬ IsMulCommutative S →
      ∀ p : H →* S, Function.Surjective p →
        log (Nat.card S:ℝ) ≤ B ∨ ∃ m : ℕ, Nonempty (S ≃* alternatingGroup (Fin m))

def CompositionTwoThirds : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (B : ℝ), 1 ≤ B → CompositionBound G B →
    ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
      (k:ℝ) ≤ max (B^5668) (exp (10^23 * log (2*((productMatrix f).rank:ℝ))^(2/3:ℝ)))

def AlternatingTwoThirds : Prop :=
  ∀ (G : Type) [Group G] [Fintype G],
    (∀ H : Subgroup G, H.IsSubnormal →
      ∀ (S : Type) [Group S] [IsSimpleGroup S], ¬ IsMulCommutative S →
        ∀ p : H →* S, Function.Surjective p →
          ∃ m : ℕ, Nonempty (S ≃* alternatingGroup (Fin m))) →
    ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
      (k:ℝ) ≤ exp (10^23 * log (2*((productMatrix f).rank:ℝ))^(2/3:ℝ))

end LogRank
