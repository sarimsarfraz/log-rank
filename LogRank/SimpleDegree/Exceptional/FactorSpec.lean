module
public import LogRank.SimpleDegree.Exceptional.OctonionSpec
public import LogRank.SimpleDegree.Exceptional.E8Model
public import LogRank.SimpleDegree.Exceptional.LargeReeModel

/-!
# Concrete exceptional matrix groups as composition factors

The ambient group may have arbitrary solvable layers. The nonabelian
factors may come from different groups and different finite fields.
-/

@[expose] public section
noncomputable section
namespace LogRank

open Exceptional Real

def E8Factor (S : Type) [Group S] : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F), CentralImage (splitE8 F) S

def LargeReeFactor (S : Type) [Group S] : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 2) (m : ℕ),
    Nat.card F = 2^(2*m+1) ∧ CentralImage (largeReeGroup F m) S

def ExceptionalFactor (S : Type) [Group S] : Prop :=
  OctonionFactor S ∨ E8Factor S ∨ SuzukiFactor S ∨ SmallReeFactor S ∨ LargeReeFactor S

/-- The classical alternative includes all alternating groups and also
the small-order clause of ListedFactor. -/
def ConcreteFactor (S : Type) [Group S] : Prop :=
  ClassicalFactor S ∨ ExceptionalFactor S

def ConcreteTwoThirds : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], OnFactors G ConcreteFactor →
    ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
      (k:ℝ) ≤ exp (10^23 * log (2*((productMatrix f).rank:ℝ))^(2/3:ℝ))

def ConcreteClassification : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    ¬ IsMulCommutative S → ConcreteFactor S

end LogRank

