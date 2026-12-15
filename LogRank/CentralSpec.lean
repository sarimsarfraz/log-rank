module

public import LogRank.ProductSpec

/-!
# Two-sided translations and groups of class at most two

For the first condition, a family of commuting two-sided translations
sends the identity to every element. For the second, the commutators
are central and elements of the central quotient have square roots.
-/
@[expose] public section
noncomputable section
open scoped Classical commutatorElement
namespace LogRank

def Bilateral : GroupProperty := fun G _ =>
  ∃ L R : G → G, (∀ x, L x * R x = x) ∧
    ∀ x y z, L x * (L y * z * R y) * R x = L y * (L x * z * R x) * R y

def ClassTwo : GroupProperty := fun G _ =>
  ∀ x y : G, ⁅x, y⁆ ∈ Subgroup.center G

def ClassTwoHalves : GroupProperty := fun G _ =>
  ClassTwo G ∧ ∀ x : G, ∃ a : G, x / (a * a) ∈ Subgroup.center G

def OddClassTwoSubpower : Prop := GroupSubpower (fun G _ =>
  ClassTwo G ∧ Odd (Nat.card (G ⧸ Subgroup.center G)))

def OddCommutatorSubpower : Prop := GroupSubpower (fun G _ =>
  ClassTwo G ∧ ∀ x y : G, Odd (orderOf ⁅x, y⁆))

def ClassTwoHalvesCoverSubpower : Prop := GroupCoverSubpower ClassTwoHalves

end LogRank
