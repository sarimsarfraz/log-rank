module
public import LogRank.Ordered.Peeling
public import LogRank.Ordered.Extract
public import LogRank.OrderedVector.Spec

/-! A translation-invariant test for full sets of witnesses. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}

/-- Test k observed path points. The entries are in the public order of
the witness tuple. Their times need not be consecutive. -/
abbrev Test (E : Type) := ∀ k : ℕ, (Fin k → E) → Prop

abbrev Times (l r k : ℕ) := Fin k → ↥(Icc l r)

def Event (w : Test E) (s : ℕ → X → Y → E) (k l r : ℕ) (x : X) (y : Y) : Prop :=
  ∃ τ : Times l r k, w k (fun i => s (τ i) x y)

def Quiet (w : Test E) (s : ℕ → X → Y → E) (k l r : ℕ)
    (S : Finset X) (T : Finset Y) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, ¬ Event w s k l r x y

def record (s : ℕ → X → Y → E) (j : ℕ) (τ : Times l r k)
    (x : X) (y : Y) (i : Fin k) : E := delta s j (τ i) x y

/-- At a marker Bob knows the relative positions of a full tuple. -/
def Marker (w : Test E) (s : ℕ → X → Y → E) (k l r j : ℕ)
    (S : Finset X) (T : Finset Y) : Prop :=
  j ∈ Icc l r ∧ ∃ τ : Times l r k, Column (record s j τ) S T ∧
    ∀ x ∈ S, ∀ y ∈ T, w k (record s j τ x y)

/-- When no larger tuple occurs on this interval, a pair of relative
witnesses pins down the translation between their anchors. -/
def Alignment (w : Test E) (s : ℕ → X → Y → E) (m d : ℕ) : Prop :=
  ∀ k, 2 ≤ k → k ≤ d → ∀ l r, l ≤ r → r ≤ m →
  ∀ (S : Finset X) (T : Finset Y), Quiet w s (k+1) l r S T →
    ∀ i j, Marker w s k l r i S T → Marker w s k l r j S T →
      Column (delta s i j) S T

def detectorBits (k d : ℕ) := 20*k^2*d

def Detects (w : Test E) (s : ℕ → X → Y → E) (m d : ℕ) : Prop :=
  ∀ k, 3 ≤ k → k ≤ d → ∀ l r, l ≤ r → r ≤ m →
    ∃ f : X → Y → ℝ, TwoThirds.Factors f (2^(detectorBits k d - 1)) ∧
      (∀ x y, 0 ≤ f x y) ∧ ∀ x y, Event w s k l r x y ↔ f x y ≠ 0

structure Rules (w : Test E) (s : ℕ → X → Y → E) (m d : ℕ) : Prop where
  pair : ∀ z, w 2 z ↔ z 0 ≠ z 1
  distinct : ∀ k z, w k z → Function.Injective z
  shift : ∀ k z a, w k (fun i => z i - a) ↔ w k z
  align : Alignment w s m d
  detects : Detects w s m d

end LogRank.Ordered
