module
public import LogRank.Ordered.Probe
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Communication of cospherical displacements

Each input pair may have a different center and radius. Only the
dimension of the affine hull of its own path is bounded.
-/
@[expose] public section
noncomputable section
namespace LogRank.Ordered.Sphere
open Finset
open scoped Classical RealInnerProductSpace

variable {X Y : Type}

def affine (E : Type) [AddCommGroup E] [Module ℝ E] : Test E :=
  fun _ z => AffineIndependent ℝ z

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Cospherical (s : ℕ → X → Y → E) (m : ℕ) : Prop :=
  ∀ x y, ∃ o : E, ∃ r : ℝ, ∀ i ≤ m, ‖s i x y - o‖ = r

def LowDim (s : ℕ → X → Y → E) (m k : ℕ) : Prop :=
  ∀ x y, Module.finrank ℝ
    (vectorSpan ℝ (Set.range fun i : Fin (m+1) => s i x y)) < k

def SphereSums : Prop :=
  ∃ C : ℕ, ∀ {X Y E : Type} [Fintype X] [Fintype Y] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m c k : ℕ) (s : ℕ → X → Y → E),
    (∀ x y, s 0 x y = 0) → VectorSteps s m c → Cospherical s m → LowDim s m k →
    BobProtocol (s m) ((C * (Nat.clog 2 (2+m)+c)^3)^(k-1))

end LogRank.Ordered.Sphere
