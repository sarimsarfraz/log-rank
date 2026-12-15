module

public import LogRank.MultiplicativeWalk.Spec

/-!
# Adaptive multiplicative moves against arbitrary row restrictions
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

open Real

/-- On the specified rows a function agrees with a member of V. -/
def Fits (S : Finset X) (V : Submodule ℝ (X → ℝ)) (v : X → ℝ) : Prop :=
  ∃ u ∈ V, ∀ x ∈ S, u x = v x

def Flat (S : Finset X) (g : X → Bool) := ∃ b : Bool, ∀ x ∈ S, g x = b

/-- The row set may shrink arbitrarily before each choice. If the
column is still nonconstant, choose a nonconstant generator and a space
W for the continuation. On the surviving rows both W and its product
with the chosen generator must lie in the old space. One may always
take W to be the full intersection of those two restricted spaces. -/
def Defend (χ : I → X → Bool) (g : X → Bool) :
    ℕ → Finset X → Submodule ℝ (X → ℝ) → Prop
  | 0, S, V => Fits S V (fun x => sign (g x))
  | h+1, S, V => Fits S V (fun x => sign (g x)) ∧
      ∀ A ⊆ S, Flat A g ∨ ∃ i : I, ¬ Flat A (χ i) ∧
        ∃ W : Submodule ℝ (X → ℝ),
          (∀ v ∈ W, Fits A V v ∧ Fits A V (fun x => v x * sign (χ i x))) ∧
          Defend χ g h A W

def Adaptive [Fintype X] (χ : I → X → Bool) (f : X → Y → Bool)
    (W : Submodule ℝ (X → ℝ)) (h : ℕ) : Prop :=
  ∀ y, Defend χ (fun x => f x y) h univ W

def AdaptiveReduction : Prop :=
  ∀ {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y] (χ : I → X → Bool)
    (f : X → Y → Bool) (W : Submodule ℝ (X → ℝ)) (d h B : ℕ) (δ : ℝ),
    1 ≤ d → 1 ≤ h → 0 < δ → δ ≤ 1/4 → finrank ℝ W ≤ d → Adaptive χ f W h →
    Terminal ((2*δ)^h * d) B → Protocol f (B + bill d (Fintype.card I) h δ)

def AdaptiveRootBound : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
    (χ : I → X → Bool) (f : X → Y → Bool) (W : Submodule ℝ (X → ℝ)) (d h : ℕ),
    1 ≤ d → 1 ≤ h → finrank ℝ W ≤ d → Adaptive χ f W h →
    ∃ n : ℕ, Protocol f n ∧
      (n:ℝ) ≤ C * (h+1:ℝ) * (d:ℝ)^(1/(3+h:ℝ)) * log (2*(d:ℝ))^7 *
        log (2+(Fintype.card I:ℝ))

def AdaptiveLogBound : Prop :=
  ∀ {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y] (χ : I → X → Bool)
    (f : X → Y → Bool) (W : Submodule ℝ (X → ℝ)) (d : ℕ),
    1 ≤ d → finrank ℝ W ≤ d → Adaptive χ f W (Nat.clog 2 (2*d)) →
    Protocol f (1 + (5 * Nat.clog 2 (2*d)) * (2 * Nat.clog 2 (Fintype.card I + 1) + 1))

end LogRank.MultiplicativeWalk
