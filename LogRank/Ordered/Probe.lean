module
public import LogRank.Ordered.Rules

/-! Testing a tuple by products of affine linear observations. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}

variable [Module ℝ E]

abbrev Probe (E : Type) [AddCommGroup E] [Module ℝ E] := (E →ₗ[ℝ] ℝ) × ℝ

def observe (p : Probe E) (x : E) := p.1 x + p.2

def evaluated (p : Fin k → Fin t → Probe E) (z : Fin k → E) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => ∏ a, observe (p i a) (z j)

def PolynomialTest (w : Test E) : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ t : ℕ, t ≤ k ∧ ∀ z : Fin k → E,
    w k z ↔ ∃ p : Fin k → Fin t → Probe E, (evaluated p z).det ≠ 0

end LogRank.Ordered
