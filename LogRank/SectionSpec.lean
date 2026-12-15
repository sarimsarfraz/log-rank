module
public import LogRank.TwoThirdsSpec
public import LogRank.Sections.Basic

/-!
# Multiplication matrices with bounded nonabelian simple sections

B bounds the natural logarithm of the order of every nonabelian simple
quotient of every subgroup. There is no constraint on the abelian factors,
the number of nonabelian factors, or the total order of the group.
-/

@[expose] public section
noncomputable section
namespace LogRank
open Real
open scoped Classical

def SectionTwoThirds : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (B : ℝ), 1 ≤ B → Sections.Small G B →
    ∀ f : G → Bool, ∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧
      (n:ℝ) ≤ max (B^218) (twoThirdsCost (productMatrix f).rank)

def SectionCosetTwoThirds : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (B : ℝ), 1 ≤ B → Sections.Small G B →
    ∀ f : G → Bool, ∃ (g : G) (H : Subgroup G), (∀ x : H, f (g*x) = f g) ∧
      log (H.index:ℝ) / log 2 ≤ max (B^218) (twoThirdsCost (productMatrix f).rank)

end LogRank
