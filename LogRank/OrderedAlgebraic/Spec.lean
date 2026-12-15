module

public import LogRank.OrderedVector.Spec

/-!
# Paths with a low-dimensional lifted span and no affine line in its inverse image
-/

@[expose] public section
noncomputable section
namespace LogRank.OrderedAlgebraic
open LogRank.Ordered Finset
open scoped Classical

variable {X Y V : Type} [AddCommGroup V] [Module ℝ V]

/-- An ordered product of t arbitrary affine functionals. Choosing constant
factors 1 includes every lower degree. Factors may coincide. -/
abbrev Axis (V : Type) [AddCommGroup V] [Module ℝ V] (t : ℕ) :=
  Fin t → (V →ₗ[ℝ] ℝ) × ℝ

def lift (t : ℕ) (z : V) (q : Axis V t) : ℝ := ∏ i, ((q i).1 z + (q i).2)

def pathSpan (s : ℕ → X → Y → V) (t m : ℕ) (x : X) (y : Y) :=
  Submodule.span ℝ (Set.range fun j : Fin (m+1) => lift t (s j x y))

def Thin (s : ℕ → X → Y → V) (t m k : ℕ) : Prop :=
  ∀ x y, Module.finrank ℝ (pathSpan s t m x y) ≤ k

def LineFree (s : ℕ → X → Y → V) (t m : ℕ) : Prop :=
  ∀ x y z v, (∀ a : ℝ, lift t (z + a • v) ∈ pathSpan s t m x y) → v = 0

def AlgebraicSums : Prop :=
  ∃ C : ℕ, ∀ {X Y V : Type} [Fintype X] [Fintype Y] [AddCommGroup V] [Module ℝ V]
    (m c k t : ℕ) (s : ℕ → X → Y → V), 0 < t → (∀ x y, s 0 x y = 0) →
    VectorSteps s m c → Thin s t m k → LineFree s t m →
    BobProtocol (s m) ((C*(Nat.clog 2 (2+m)+c)^3)^(k-1))

end LogRank.OrderedAlgebraic
