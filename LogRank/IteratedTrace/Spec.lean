module
public import LogRank.Switching.Spec

/-! Sign matrices and budgets for iterated trace reductions. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}


abbrev Space (X : Type) := Submodule ℝ (X → ℝ)

def rank [Fintype Y] (f : X → Y → Bool) :=
  (Matrix.of fun x y => sign (f x y)).rank

/-- An arbitrary communication bound for sign matrices through rank r. -/
def UpTo (r b : ℕ) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool), rank f ≤ r → Protocol f b

def logs (d : ℕ) := Nat.clog 2 (2+d)

end LogRank.IteratedTrace
