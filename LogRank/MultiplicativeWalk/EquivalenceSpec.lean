module

public import LogRank.MultiplicativeWalk.Spec

/-!
# Multiplicative paths as a possible characterization of low communication
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

/-- From a protocol one public space and one generator list suffice
simultaneously for every omission budget. -/
def Converse : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool) (c : ℕ),
    Protocol f c → ∃ (I : Type) (_ : Fintype I) (χ : I → X → Bool)
      (W : Submodule ℝ (X → ℝ)), Fintype.card I ≤ 2^c+1 ∧
      finrank ℝ W ≤ 2^c+1 ∧ ∀ h, Paths χ f W h

/-- Existence of paths at the logarithmic omission depth with both
parameters quasipolynomial in rank. -/
def PathConjecture : Prop :=
  ∃ C k : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool),
    let t := C * (Nat.clog 2 (2 + (Matrix.of fun x y => sign (f x y)).rank))^k
    ∃ (I : Type) (_ : Fintype I) (χ : I → X → Bool) (W : Submodule ℝ (X → ℝ))
      (d : ℕ), 1 ≤ d ∧ d ≤ 2^t ∧ Fintype.card I ≤ 2^t ∧ finrank ℝ W ≤ d ∧
        Paths χ f W (Nat.clog 2 (2*d))

end LogRank.MultiplicativeWalk
