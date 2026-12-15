module

public import LogRank.MonoidTest
public import LogRank.Inventory.Edges
public import LogRank.Heat.Posterior

/-!
# Marked records and local position tests

A record remembers its letter and all marked positions. The marks
serve as different polynomial variables. The finite sign probes can
be shared across records on the underlying position space.
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

abbrev Record (A M : Type) := A × Finset M

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}

structure LocalData (P : Table G A) (I : Type) where
  X : I → Key P
  w : Key P
  J : Finset I

namespace LocalData

variable {I : Type} [Fintype I] [DecidableEq I] (d : LocalData P I)

def test (u : G → ℂ) (g : G) (ω : Noise I G) :=
  MonoidTest.test P (row d.X) d.J ω (shift g u * charVal d.w)

structure Valid (D : ℕ) (a : Key P) (u : G → ℂ) : Prop where
  total : (∑ i, d.X i) ≠ bad
  degree : d.J.card ≤ D
  add : a + d.w = ∑ i, d.X i
  support : ∀ g, Supported P (row d.X) d.J (shift g u * charVal d.w)

end LocalData

end LogRank.MarkedPoly
