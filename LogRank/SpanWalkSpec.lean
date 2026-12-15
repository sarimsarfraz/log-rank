module
public import LogRank.OrderedVector.Spec

/-!
# Ordered sums with no length charge

q counts the real dimension of the span of the increments as functions
on input pairs. The cost below has exponent k+1 at fixed k ≥ 2.
-/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Ordered
open scoped Classical

variable {X Y E : Type} [AddCommGroup E] [Module ℝ E]

def width (s : ℕ → X → Y → E) (m : ℕ) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ
    (Set.range fun i : Fin m => fun x y => s (i.val+1) x y - s i.val x y))

/-- A weaker sufficient condition, one scalar projection at a time. -/
def Narrow (s : ℕ → X → Y → E) (m q : ℕ) : Prop :=
  ∀ L : E →ₗ[ℝ] ℝ, width (fun i x y => L (s i x y)) m ≤ q

def budget (q c k : ℕ) : ℕ :=
  let K := max 2 k
  let d := max K (Nat.clog 2 (2+q) + c)
  2^40 * K^6 * d^3 * (1024*K*d)^(K-2)

def DimensionSums : Prop :=
  ∀ {X Y E : Type} [Fintype X] [Fintype Y] [AddCommGroup E] [Module ℝ E]
    (m c k : ℕ) (s : ℕ → X → Y → E), (∀ x y, s 0 x y = 0) →
    VectorSteps s m c → VectorHeights s m k → BobProtocol (s m) (budget (width s m) c k)

def ProjectedSums : Prop :=
  ∀ {X Y E : Type} [Fintype X] [Fintype Y] [AddCommGroup E] [Module ℝ E]
    (m c k q : ℕ) (s : ℕ → X → Y → E), (∀ x y, s 0 x y = 0) →
    VectorSteps s m c → VectorHeights s m k → Narrow s m q → BobProtocol (s m) (budget q c k)

end LogRank.SpanWalk
