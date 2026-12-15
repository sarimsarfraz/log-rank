module
public import LogRank.OrderedVector.Spec

/-!
# Paths on two parabolic cylinders and two polynomial graphs

Each length counts individual discrete increments. A protocol for
the Boolean endpoint reveals the result to both parties. Increments
can be computed privately by Bob after one bit.
-/
@[expose] public section
noncomputable section
namespace LogRank.Switching
open Finset
open scoped Classical

variable {X Y : Type}

/-- The 0,1 encoding used for the endpoint and for the column basis. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

def rank [Fintype Y] (f : X → Y → Bool) : ℕ :=
  (Matrix.of fun x y => bit (f x y)).rank

/-- The unrestricted log-rank conjecture with 0,1 entries. -/
def Conjecture : Prop :=
  ∃ C k : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool),
    Protocol f (C * (Nat.clog 2 (2 + rank f))^k)

/-- The convention with ±1 entries. -/
def SignConjecture : Prop :=
  ∃ C k : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool),
    Protocol f (C * (Nat.clog 2 (2 + (Matrix.of fun x y => sign (f x y)).rank))^k)

/-- A family of endpoint problems indexed by length. -/
def Polylog (P : ∀ {X Y : Type}, (X → Y → Bool) → ℕ → Prop) : Prop :=
  ∃ C k : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (m : ℕ), P f m → Protocol f (C * (Nat.clog 2 (2+m))^k)

/-- One public coordinate and two registers, indexed by booleans. -/
abbrev Axis := Option Bool

def Axis.p : Axis := none
def Axis.u : Axis := some false
def Axis.v : Axis := some true

def reg (b : Bool) : Axis := if b then .v else .u

def Cylinders (a : Axis → ℝ) : Prop :=
  (a .u - (a .p)^2) * (a .v - (a .p)^2) = 0

/-- One-bit increments, allowing the choice of cylinder to depend on the inputs. -/
def OnCylinders (f : X → Y → Bool) (m : ℕ) : Prop :=
  ∃ s : ℕ → X → Y → Axis → ℝ, (∀ x y, s 0 x y = 0) ∧ Ordered.VectorSteps s m 1 ∧
    (∀ i ≤ m, ∀ x y, Cylinders (s i x y)) ∧ ∀ x y, s m x y .p = bit (f x y)

/-- One public test by Alice and one scalar held by Bob. -/
structure Atom (X Y : Type) where
  test : X → Bool
  coeff : Y → ℝ

structure Move (X Y : Type) where
  axis : Axis
  term : Atom X Y

def Atom.eval (a : Atom X Y) (x : X) (y : Y) : ℝ :=
  bit (a.test x) * a.coeff y

def Move.inc (a : Move X Y) (x : X) (y : Y) (j : Axis) : ℝ :=
  if j = a.axis then a.term.eval x y else 0

def point (L : List (Move X Y)) (x : X) (y : Y) (j : Axis) : ℝ :=
  (L.map fun a => a.inc x y j).sum

/-- One fixed cylinder per prefix, uniformly over all pairs. -/
def Tracked (F : ℝ → ℝ) (L : List (Move X Y)) : Prop :=
  ∀ i ≤ L.length, ∃ b : Bool, ∀ x y,
    point (L.take i) x y (reg b) = F (point (L.take i) x y .p)

def Permitted (f : X → Y → Bool) (q : X → Bool) : Prop :=
  (∃ b, ∀ x, q x = b) ∨ (∃ j, ∀ x, q x = f x j) ∨
    ∃ j k, ∀ x, q x = (f x j && f x k)

def writes (L : List (Move X Y)) : ℕ := (L.filter fun a => a.axis = .p).length

/-- The simultaneous restrictions, including the square-root bound on p-writes. -/
def Restricted (f : X → Y → Bool) (m : ℕ) : Prop :=
  ∃ L : List (Move X Y), L.length = m ∧
    (∀ a ∈ L, Permitted f a.term.test) ∧ (writes L)^2 ≤ m ∧
    Tracked (fun p => p^2) L ∧ ∀ x y, point L x y .p = bit (f x y)

/-- Coordinates in order p,z,v,w. -/
def Cubic (a : Fin 4 → ℝ) : Prop :=
  (a 0)^3 + a 1 * a 2 + a 3 = 0

/-- Coordinates in order p,z,v,w,t. -/
def Quadrics (a : Fin 5 → ℝ) : Prop :=
  (a 0)^2 + a 1 * a 2 + a 3 = 0 ∧ a 4 = (a 1)^2

/-- The selector z is a public bit for each time. A single bit
of communication may change several coordinates simultaneously. -/
def OnGraph {n : ℕ} (V : (Fin (n+2) → ℝ) → Prop) (f : X → Y → Bool) (m : ℕ) : Prop :=
  ∃ s : ℕ → X → Y → Fin (n+2) → ℝ, (∀ x y, s 0 x y = 0) ∧ Ordered.VectorSteps s m 1 ∧
    (∀ i ≤ m, ∃ z : Bool, ∀ x y, s i x y 1 = bit z ∧ V (s i x y)) ∧
    ∀ x y, s m x y 0 = bit (f x y)

def OnCubic (f : X → Y → Bool) (m : ℕ) : Prop :=
  OnGraph (n := 2) Cubic f m

def OnQuadrics (f : X → Y → Bool) (m : ℕ) : Prop :=
  OnGraph (n := 3) Quadrics f m

end LogRank.Switching
