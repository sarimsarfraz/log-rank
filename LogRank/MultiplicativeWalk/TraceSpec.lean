module

public import LogRank.MultiplicativeWalk.Space

/-!
# Rank reduction using sums of kernels of arbitrary traces
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

open Real
namespace Traces

/-- Dimension of the restrictions of W to A, represented by zero
extensions to the original row domain. -/
def dim (W : Submodule ℝ (X → ℝ)) (A : Finset X) :=
  finrank ℝ (cut W A)

/-- Each summand belongs to W and vanishes on the named trace. The
decomposition itself only has to hold on the current row set. -/
def Decomposition (W : Submodule ℝ (X → ℝ)) (A : Finset X)
    (g : X → Bool) {k : ℕ} (R : Fin k → Finset X) : Prop :=
  ∃ w : Fin k → X → ℝ, (∀ i, w i ∈ W ∧ ∀ x ∈ R i, w i x = 0) ∧
    ∀ x ∈ A, ∑ i, w i x = sign (g x)

def Fixed (f : X → Y → Bool) (W : Submodule ℝ (X → ℝ))
    (D : Finset (Finset X)) (k : ℕ) : Prop :=
  ∀ A : Finset X, A.Nonempty → ∀ y, Flat A (fun x => f x y) ∨
    ∃ R : Fin k → Finset X, (∀ i, R i ∈ D ∧ (A ∩ R i).Nonempty) ∧
      Decomposition W A (fun x => f x y) (fun i => A ∩ R i)

/-- The public dictionary can change after any row deletion. When one
column cannot be handled on high traces, an auxiliary witness must be
nonzero and have support covered by low traces on the current rows. -/
def Adaptive (f : X → Y → Bool) (W Z : Submodule ℝ (X → ℝ)) (N k : ℕ)
    (δ : ℝ) : Prop :=
  ∀ A : Finset X, A.Nonempty →
    ∃ D : Finset (Finset X), D.card ≤ N ∧ (∀ R ∈ D, R ⊆ A) ∧
      (∀ y, Flat A (fun x => f x y) ∨
        ∃ R : Fin k → Finset X, (∀ i, R i ∈ D) ∧
          Decomposition W A (fun x => f x y) R) ∧
      ((∀ y, Flat A (fun x => f x y) ∨
        ∃ R : Fin k → Finset X, (∀ i, R i ∈ D ∧ (1-δ) * dim W A < dim W (R i)) ∧
          Decomposition W A (fun x => f x y) R) ∨
       ∃ z ∈ Z, (∃ x ∈ A, z x ≠ 0) ∧
         ∀ x ∈ A, z x ≠ 0 → ∃ R ∈ D, x ∈ R ∧ (dim W R:ℝ) ≤ (1-δ) * dim W A)

def traceBill (d N L k : ℕ) (δ : ℝ) :=
  1 + Nat.clog 2 (N^k+1) + ⌈log (2*(d:ℝ)) / δ⌉₊ * Nat.clog 2 (L*N+1)

def AdaptiveBound : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (W Z : Submodule ℝ (X → ℝ)) (d N L k B : ℕ) (δ : ℝ),
    1 ≤ d → 0 < δ → δ ≤ 1/4 → finrank ℝ W ≤ d → finrank ℝ Z ≤ L →
    Adaptive f W Z N k δ → Terminal (k*δ*d) B →
    Protocol f (B + traceBill d N L k δ)

def FixedBound : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (W : Submodule ℝ (X → ℝ)) (D : Finset (Finset X)) (d k B : ℕ) (δ : ℝ),
    1 ≤ d → 0 < δ → δ ≤ 1/4 → finrank ℝ W ≤ d →
    Fixed f W D k → Terminal (k*δ*d) B →
    Protocol f (B + traceBill d D.card D.card k δ)

end Traces

end LogRank.MultiplicativeWalk
