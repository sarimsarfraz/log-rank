module

public import LogRank.OrderedAlgebraic.VarietySpec

/-!
# Polynomial constraints in the varying affine hulls of individual paths
-/

@[expose] public section
noncomputable section
namespace LogRank.OrderedAlgebraic
open LogRank.Ordered Finset
open scoped Classical

variable {X Y V : Type} [AddCommGroup V] [Module ℝ V]

/-- Since the path starts at zero, its span equals its affine hull. -/
def positions (s : ℕ → X → Y → V) (m : ℕ) (x : X) (y : Y) :=
  Submodule.span ℝ (Set.range fun j : Fin (m+1) => s j x y)

/-- The measurements and polynomial equations may depend on both inputs.
The no-line condition is tested only inside this particular path's span. -/
def LocalVariety (s : ℕ → X → Y → V) (t m d : ℕ) : Prop :=
  ∀ x y, Module.finrank ℝ (positions s m x y) ≤ d ∧
    ∃ (ι : Type) (u : V →ₗ[ℝ] (ι → ℝ)) (P : Set (MvPolynomial ι ℝ)),
    (∀ p ∈ P, p.totalDegree ≤ t ∧ ∀ j ≤ m, MvPolynomial.eval (u (s j x y)) p = 0) ∧
    ∀ z ∈ positions s m x y, ∀ v ∈ positions s m x y,
      (∀ a : ℝ, ∀ p ∈ P, MvPolynomial.eval (u (z + a • v)) p = 0) → v = 0

def IntrinsicSums : Prop :=
  ∃ C : ℕ, ∀ {X Y V : Type} [Fintype X] [Fintype Y] [AddCommGroup V] [Module ℝ V]
    (m c d t : ℕ) (s : ℕ → X → Y → V), 0 < t → (∀ x y, s 0 x y = 0) →
    VectorSteps s m c → LocalVariety s t m d →
    BobProtocol (s m) ((C*(Nat.clog 2 (2+m)+c)^3)^((d+t).choose t - 2))

end LogRank.OrderedAlgebraic
