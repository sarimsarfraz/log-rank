module

public import Challenge

/-!
# Rank reduction for multiplicative paths in one fixed function space
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

open Real

/-- Each sign column has a private finite path to a constant, with pointwise
multiplication by public signs as steps. Every intermediate state remains
in W even after undoing any fewer than h of the steps used so far. -/
def Paths (χ : I → X → Bool) (f : X → Y → Bool) (W : Submodule ℝ (X → ℝ)) (h : ℕ) : Prop :=
  ∀ y : Y, ∃ (m : ℕ) (i : ℕ → I) (s : ℕ → X → ℝ) (b : Bool),
    (∀ x, s 0 x = sign (f x y)) ∧ (∀ x, s m x = sign b) ∧
    (∀ j < m, ∀ x, s (j+1) x = s j x * sign (χ (i j) x)) ∧
    (∀ j ≤ m, ∀ A ⊆ range j, A.card < h →
      (fun x => s j x * ∏ t ∈ A, sign (χ (i t) x)) ∈ W)

/-- A protocol budget for arbitrary sign matrices up to a given rank. -/
def Terminal (u : ℝ) (B : ℕ) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool),
    ((Matrix.of fun x y => sign (f x y)).rank:ℝ) ≤ u → Protocol f B

def bill (d R h : ℕ) (δ : ℝ) :=
  1 + (⌈log (2*(d:ℝ)) / δ⌉₊ + h) * (2 * Nat.clog 2 (R+1) + 1)

def Reduction : Prop :=
  ∀ {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y] (χ : I → X → Bool)
    (f : X → Y → Bool) (W : Submodule ℝ (X → ℝ)) (d h B : ℕ) (δ : ℝ),
    1 ≤ d → 1 ≤ h → 0 < δ → δ ≤ 1/4 → finrank ℝ W ≤ d → Paths χ f W h →
    Terminal ((2*δ)^h * d) B → Protocol f (B + bill d (Fintype.card I) h δ)

def RootBound : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
    (χ : I → X → Bool) (f : X → Y → Bool) (W : Submodule ℝ (X → ℝ)) (d h : ℕ),
    1 ≤ d → 1 ≤ h → finrank ℝ W ≤ d → Paths χ f W h →
    ∃ n : ℕ, Protocol f n ∧
      (n:ℝ) ≤ C * (h+1:ℝ) * (d:ℝ)^(1/(3+h:ℝ)) * log (2*(d:ℝ))^7 *
        log (2+(Fintype.card I:ℝ))

def LogBound : Prop :=
  ∀ {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y] (χ : I → X → Bool)
    (f : X → Y → Bool) (W : Submodule ℝ (X → ℝ)) (d : ℕ),
    1 ≤ d → finrank ℝ W ≤ d → Paths χ f W (Nat.clog 2 (2*d)) →
    Protocol f (1 + (5 * Nat.clog 2 (2*d)) * (2 * Nat.clog 2 (Fintype.card I + 1) + 1))

end LogRank.MultiplicativeWalk
