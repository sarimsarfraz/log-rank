module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Log-rank for addition matrices and arbitrary two-valued matrices

Addition inputs belong to finite abelian groups. Their Boolean outputs
represent the signs ±1. The general bounds allow any finite input sets
and any injective encoding of the answers by real numbers.
The three inductive predicates are proof trees. Their natural number index
is a worst-case budget. A labeled leaf can leave any part of it unused.
-/
@[expose] public section
noncomputable section
open scoped Classical ComplexConjugate

namespace LogRank

def sign (b : Bool) : ℝ := if b then 1 else -1

variable {G : Type} [AddCommGroup G]

def additionMatrix (f : G → Bool) : Matrix G G ℝ :=
  Matrix.of fun x y => sign (f (x + y))

/-- Each internal node queries a single linear form over the two-element field.
On a binary space these are exactly the additive maps to ZMod 2. -/
inductive ParityTree : (G → Bool) → ℕ → Prop
  | leaf (b : Bool) (n : ℕ) : ParityTree (fun _ => b) n
  | ask (q : G →+ ZMod 2) (F : ZMod 2 → G → Bool) (n : ℕ)
      (child : ∀ b, ParityTree (F b) n) :
      ParityTree (fun x => F (q x) x) (n + 1)

/-- One query returns the exact character value. Unused answers may be
assigned arbitrary leaves. The bit charge is the ceiling of log₂(order). -/
inductive CharacterTree : (G → Bool) → ℕ → Prop
  | leaf (b : Bool) (n : ℕ) : CharacterTree (fun _ => b) n
  | ask (q : AddChar G ℂ) (F : ℂ → G → Bool) (n : ℕ)
      (child : ∀ z, CharacterTree (F z) n) :
      CharacterTree (fun x => F (q x) x) (n + Nat.clog 2 (addOrderOf q))

/-- Deterministic binary communication with a common output at each leaf.
Each bit depends only on the sender's private input and the path so far. -/
inductive Protocol {X Y : Type} : (X → Y → Bool) → ℕ → Prop
  | leaf (b : Bool) (n : ℕ) : Protocol (fun _ _ => b) n
  | alice (q : X → Bool) (F : Bool → X → Y → Bool) (n : ℕ)
      (child : ∀ b, Protocol (F b) n) :
      Protocol (fun x y => F (q x) x y) (n + 1)
  | bob (q : Y → Bool) (F : Bool → X → Y → Bool) (n : ℕ)
      (child : ∀ b, Protocol (F b) n) :
      Protocol (fun x y => F (q y) x y) (n + 1)

variable [Fintype G]

def coeff (f : G → Bool) (s : AddChar G ℂ) : ℂ :=
  (∑ x, (sign (f x) : ℂ) * conj (s x)) / Fintype.card G

def support (f : G → Bool) : Finset (AddChar G ℂ) :=
  Finset.univ.filter fun s => coeff f s ≠ 0

def sparsity (f : G → Bool) : ℕ := (support f).card

def RankIdentity : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (f : G → Bool),
    (additionMatrix f).rank = sparsity f

abbrev Cube (n : ℕ) := Fin n → ZMod 2

def XorSubpower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Cube n → Bool),
    ∃ k : ℕ, ParityTree f k ∧ (k : ℝ) ≤ C * (sparsity f : ℝ) ^ ε

def AbelianSubpower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (f : G → Bool),
      ∃ k : ℕ, CharacterTree f k ∧ (k : ℝ) ≤ C * (sparsity f : ℝ) ^ ε ∧
        Protocol (fun x y => f (x + y)) (2 * k) ∧
        ((2 * k : ℕ) : ℝ) ≤ 2 * C * ((additionMatrix f).rank : ℝ) ^ ε

/-- Quantifying over every valid protocol budget includes the optimum. -/
def XorLifting : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Cube n → Bool) (D : ℕ),
    Protocol (fun x y => f (x + y)) D →
    ∃ k : ℕ, ParityTree f k ∧
      (k : ℝ) ≤ C * ((D : ℝ) + 1) * Real.log (2 * (sparsity f : ℝ)) ^ 4

/-! ## Arbitrary finite matrices and correlated input distributions -/
open Matrix Finset Real

/-- Every distribution of mass one has a monochromatic rectangle of
mass at least `2^(-B)`. -/
def JointRectangle {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (B : ℝ) : Prop :=
  ∀ μ : X × Y → ℝ, (∀ z, 0 ≤ μ z) → (∑ z, μ z) = 1 →
    ∃ (S : Finset X) (T : Finset Y) (b : Bool),
      (∀ x ∈ S, ∀ y ∈ T, f x y = b) ∧
      (2:ℝ)^(-B) ≤ ∑ z ∈ S ×ˢ T, μ z

def tangentRate (C c r : ℝ) : ℝ :=
  exp (C * (log (2 + r)) ^ (1 - c))

/-- A single pair of constants for all encodings, matrices and joint laws. -/
def TangentBound : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (g : Bool → ℝ), Function.Injective g → ∀ f : X → Y → Bool,
    let r := (Matrix.of fun x y => g (f x y)).rank
    (∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ tangentRate C c r) ∧
    JointRectangle f (tangentRate C c r)

/-- The all-matrix subpower consequence, with a uniform constant at each ε. -/
def GeneralSubpower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (g : Bool → ℝ), Function.Injective g → ∀ f : X → Y → Bool,
    let r := (Matrix.of fun x y => g (f x y)).rank
    ∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ C * (r:ℝ)^ε

/-- A second general bound with a separate proof. -/
def scaleRate (C c r : ℝ) : ℝ :=
  exp (C * log (2 + r) * exp (-c * √(log (2 + log (2 + r)))))

/-- Includes both the zero-one and sign encodings, with uniform constants. -/
def ScaleBound : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (g : Bool → ℝ), Function.Injective g → ∀ f : X → Y → Bool,
    let r := (Matrix.of fun x y => g (f x y)).rank
    (∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ scaleRate C c r) ∧
    JointRectangle f (scaleRate C c r)

end LogRank
