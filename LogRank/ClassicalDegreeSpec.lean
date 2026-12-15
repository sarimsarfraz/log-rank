module
public import LogRank.LinearSpec
public import LogRank.ClassicalDegree.FormsSpec
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# A finite-group protocol with classical composition factors

We use the explicit determinant-one stabilizers in
`LogRank.ClassicalDegree.FormsSpec`. A central quotient of either
the stabilizer itself or its commutator subgroup is allowed.
-/

@[expose] public section
noncomputable section
namespace LogRank
open Real Subgroup ClassicalDegree
open scoped Classical

def CentralImage (G S : Type) [Group G] [Group S] : Prop :=
  ∃ p : G →* S, Function.Surjective p ∧ p.ker ≤ center G

/-- The quadratic form is x · y + q(z). The tail may have zero, one
or two coordinates, or more when there are enough hyperbolic pairs. -/
def OrthogonalFactor (S : Type) [Group S] : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (n t : ℕ) (q : (Fin t → F) → F),
    2 ≤ n ∧ t ≤ n ∧
    (CentralImage (orthogonal (Fin n) q) S ∨
      CentralImage (_root_.commutator (orthogonal (Fin n) q)) S)

/-- The form is c σ(x) · y′ + σ(c σ(x′) · y) + h(z,z′).
This includes a single hyperbolic pair with a one-dimensional tail. -/
def UnitaryFactor (S : Type) [Group S] : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (n t : ℕ)
    (σ : F →+* F) (c : F) (h : (Fin t → F) → (Fin t → F) → F),
    Function.Involutive σ ∧ σ ≠ RingHom.id F ∧ 1 ≤ n ∧ t ≤ max n 2 ∧
    (CentralImage (unitary (Fin n) σ c h) S ∨
      CentralImage (_root_.commutator (unitary (Fin n) σ c h)) S)

def ClassicalFactor (S : Type) [Group S] : Prop :=
  ListedFactor S ∨ OrthogonalFactor S ∨ UnitaryFactor S

def ClassicalTwoThirds : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], OnFactors G ClassicalFactor →
    ∀ f : G → Bool, ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
      (k:ℝ) ≤ exp (10^23 * log (2*((productMatrix f).rank:ℝ))^(2/3:ℝ))

end LogRank
