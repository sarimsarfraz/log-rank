module
public import LogRank.CosetCharts.Spec
public import Mathlib.GroupTheory.GroupAction.Primitive

/-!
# The action on one orbit of a point stabilizer

For a primitive action of G on X, M is the stabilizer of x and Δ is the
M-orbit of y. The criterion only tests the induced group on Δ. The first
alternative below needs no structural information about this group.
-/
@[expose] public section
noncomputable section
namespace LogRank.CosetCharts
open MulAction Real
open scoped Classical

def LocalBound (G : Type) [Group G] {X : Type} [MulAction G X] (x y : X) (B : ℝ) : Prop :=
  log (Nat.factorial (orbit (stabilizer G x) y).ncard : ℝ) ≤ B ∨
    CompositionBound (toPermHom (stabilizer G x) ↥(orbit (stabilizer G x) y)).range B ∧
      10^4 * (1 + log (Nat.card X:ℝ))^2 ≤ B

/-- For a single group we can pay directly for the cosets. This statement
does not require a bound on the degree of the permutation action. -/
def OrbitalTwoThirds : Prop :=
  ∀ (G X : Type) [Group G] [Fintype G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] [IsPreprimitive G X] (x y : X), x ≠ y →
    ∀ B : ℝ, LocalBound G x y B → ∀ f : G → Bool,
    ∃ k : ℕ, Protocol (fun a b => f (a*b)) k ∧
      (k:ℝ) ≤ 2 * (Nat.clog 2 (Nat.card X):ℝ) +
        max (B^5668) (exp (10^23 * log (2*((productMatrix f).rank:ℝ))^(2/3:ℝ)))

def OrbitalFactor (G : Type) [Group G] (r c : ℕ) (B : ℝ) : Prop :=
  ∃ (X : Type) (_ : Finite X) (_ : MulAction G X) (_ : FaithfulSMul G X)
    (_ : IsPreprimitive G X) (x y : X), x ≠ y ∧
      LocalBound G x y B ∧ IndexBound (stabilizer G x) r c

/-- When each factor has polynomial permutation degree in its nontrivial
irreducible degrees, the cost has no term counting factors. -/
def OrbitalProductTwoThirds : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (S : I → Type)
    [∀ i, Group (S i)] [∀ i, Fintype (S i)] (c : ℕ) (B : ℝ) (f : (∀ i, S i) → Bool),
    (∀ i, OrbitalFactor (S i) (productMatrix f).rank c B) →
    ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧ (k:ℝ) ≤ cost (productMatrix f).rank (c+2) B

end LogRank.CosetCharts
