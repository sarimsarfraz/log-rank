module
public import LogRank.OrderedVector.Spec

/-!
# Private walks over a public dictionary

In the abstract version both the step index and the column are Bob's input
to a single protocol. In the dictionary version each list is finite, with
no uniform length parameter in the conclusion.
-/
@[expose] public section
noncomputable section
namespace LogRank.PrivateWalk
open Finset Ordered
open scoped Classical

variable {X Y E I : Type} [AddCommGroup E]

def PrivateSteps (s : ℕ → X → Y → E) (m c : ℕ) : Prop :=
  BobProtocol (fun x (z : Fin m × Y) => s (z.1.val+1) x z.2 - s z.1.val x z.2) c

def budget (c k : ℕ) : ℕ :=
  let K := max 2 k
  (1024*K^2*max K (c+1))^K

def PrivateSums : Prop :=
  ∀ {X Y E : Type} [Fintype X] [Fintype Y] [AddCommGroup E] [Module ℝ E]
    (m c k : ℕ) (s : ℕ → X → Y → E), (∀ x y, s 0 x y = 0) →
    PrivateSteps s m c → VectorHeights s m k → BobProtocol (s m) (budget c k)

def value (D : I → X → Bool) (x : X) (L : List (I × E)) : E :=
  (L.map fun t => if D t.1 x then t.2 else 0).sum

def bounded (D : I → X → Bool) (L : Y → List (I × E)) (k : ℕ) : Prop :=
  ∀ x y, ((Icc 0 (L y).length).image (fun j => value D x ((L y).take j))).card ≤ k

def DictionarySums : Prop :=
  ∀ {X Y I E : Type} [Fintype X] [Fintype Y] [Fintype I] [AddCommGroup E] [Module ℝ E]
    (D : I → X → Bool) (L : Y → List (I × E)) (k : ℕ), bounded D L k →
    BobProtocol (fun x y => value D x (L y)) (budget (1+Nat.clog 2 (Fintype.card I)) k)

end LogRank.PrivateWalk
