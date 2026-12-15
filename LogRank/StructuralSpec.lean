module
public import LogRank.ClassicalDegreeSpec
public import LogRank.DifferenceSpec
public import LogRank.SeparationSpec
public import LogRank.SimpleDegree.SuzukiModel
public import LogRank.SimpleDegree.ReeModel

/-!
# Structural conditions on nonabelian simple composition factors

Each factor may satisfy a different condition. The assertion of the
alternative for every finite simple group is a separate proposition.
-/
@[expose] public section
noncomputable section
namespace LogRank
open SimpleDegree Real Subgroup
open scoped Classical MatrixGroups

/-- S contains a central quotient of a special linear group of sufficiently
large degree relative to the size of S. The map need not be onto. -/
def ContainsLinear (S : Type) [Group S] : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (n : ℕ),
    2 ≤ n ∧ Nat.card S ≤ Nat.card F ^ (200*n)^2 ∧
    ∃ p : SL(n,F) →* S, p.ker ≤ center (SL(n,F))

def SuzukiFactor (S : Type) [Group S] : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 2) (m : ℕ),
    Nat.card F = 2^(2*m+1) ∧ CentralImage (suzukiGroup F m) S

def SmallReeFactor (S : Type) [Group S] : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 3) (m : ℕ),
    Nat.card F = 3^(2*m+1) ∧ CentralImage (smallReeGroup F m) S

def StructuralFactor (S : Type) [Group S] : Prop :=
  ClassicalFactor S ∨ SuzukiFactor S ∨ SmallReeFactor S ∨ ContainsLinear S ∨
    ManySeparated S ∨ FewDifferences S

def StructuralTwoThirds : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], OnFactors G StructuralFactor →
    ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
      (k:ℝ) ≤ exp (10^23 * log (2*((productMatrix f).rank:ℝ))^(2/3:ℝ))

def SimpleStructure : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    ¬ IsMulCommutative S → StructuralFactor S

end LogRank
