module

public import LogRank.MultiplicativeWalk.AdaptiveSpec

/-!
# Application statements for multiplicative paths
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

open Real

/-- A public family of signs separates each column using only generators
whose products with it belong to W. -/
def Separates (χ : I → X → Bool) (f : X → Y → Bool) (W : Submodule ℝ (X → ℝ)) : Prop :=
  ∀ y, (fun x => sign (f x y)) ∈ W ∧ ∀ x x' : X,
    (∀ i, (fun z => sign (f z y) * sign (χ i z)) ∈ W → χ i x = χ i x') →
      f x y = f x' y

def OneStepBound : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
    (χ : I → X → Bool) (f : X → Y → Bool) (W : Submodule ℝ (X → ℝ)) (d : ℕ),
    1 ≤ d → finrank ℝ W ≤ d → Separates χ f W →
    ∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ C * (d:ℝ)^(1/4:ℝ) * log (2*(d:ℝ))^7 *
      log (2+(Fintype.card I:ℝ))

def monomial (χ : I → X → Bool) (L : List I) (x : X) :=
  (L.map fun i => sign (χ i x)).prod

/-- The space of polynomial functions of degree at most t in the given
row coordinates. The empty word is the constant one. -/
def polynomials (χ : I → X → Bool) (t : ℕ) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ {v | ∃ L : List I, L.length ≤ t ∧ v = monomial χ L}

def PolynomialBound : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
    (χ : I → X → Bool) (f : X → Y → Bool) (d h : ℕ),
    1 ≤ d → 1 ≤ h → finrank ℝ (polynomials χ (h+1)) ≤ d →
    (∀ y, (fun x => sign (f x y)) ∈ polynomials χ 1) →
    ∃ n : ℕ, Protocol f n ∧
      (n:ℝ) ≤ C * (h+1:ℝ) * (d:ℝ)^(1/(3+h:ℝ)) * log (2*(d:ℝ))^7 *
        log (2+(Fintype.card I:ℝ))

def parity {m : ℕ} (x y : Cube m) : Bool := decide ((∑ a, x a * y a) = 0)

/-- Every vertex is reachable from a fixed one by steps inside the set.
Equivalently, a subset containing the fixed vertex and closed under all
such steps must be the entire set. -/
def Connected {m : ℕ} {J : Type} (v : J → Cube m) (steps : I → Cube m) : Prop :=
  ∃ a : J, ∀ P : J → Prop, P a →
    (∀ j j' i, v j' = v j + steps i → P j → P j') → ∀ j, P j

/-- Input columns may use any subset of a connected family. Rank is
measured on the full family before multiplying through by a row sign. -/
def ConnectedBound : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {I X Y J : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype J]
    {m : ℕ} (u : X → Cube m) (v : J → Cube m) (p : Y → J) (steps : I → Cube m)
    (d : ℕ), 1 ≤ d → (Matrix.of fun x j => sign (parity (u x) (v j))).rank ≤ d →
    Connected v steps →
    ∃ n : ℕ, Protocol (fun x y => parity (u x) (v (p y))) n ∧
      (n:ℝ) ≤ C * (d:ℝ)^(1/4:ℝ) * log (2*(d:ℝ))^7 *
        log (2+(Fintype.card I:ℝ)) + 1

end LogRank.MultiplicativeWalk
