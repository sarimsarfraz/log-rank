module
public import LogRank.BinaryPencil.Spec

/-! Necessary collisions and the effect of unrestricted private quadratic shifts. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise

variable {I J : Type}


open Module Matrix

/-- Same pair, in either order. -/
def Same (i j k l : J) : Prop := (i=k ∧ j=l) ∨ (i=l ∧ j=k)

/-- All columns in T are tested against every binary row.
The coefficients may vary with the column. The tested pair must stay active. -/
def ForcedCollision : Prop :=
  ∀ {I U V : Type} [Fintype I] [Fintype U] [Fintype V]
    (A : I → Matrix U V F) (a : (V → F) → I → ℝ) (T : Finset (V → F)) (k d : ℕ),
    Fintype.card I ≤ 2^k → 2^Fintype.card V ≤ 2^d*T.card →
    (∀ y ∈ T, ∀ x : U → F, (∑ i, a y i * phase (x ⬝ᵥ (A i *ᵥ y)))^2 = 1) →
    ∀ i j, i ≠ j → (∀ y ∈ T, a y i ≠ 0 ∧ a y j ≠ 0) →
    ∃ p q, ¬Same i j p q ∧ ((A i + A j) - (A p + A q)).rank ≤ 2*k + d

def feature (z : I → F) : I ⊕ (I × I) → F :=
  Sum.elim z (fun ij => z ij.1 * z ij.2)

/-- The private side can add any polynomial whose linear and quadratic
coefficients are freely chosen while keeping the other data fixed. -/
def FullShifts [Fintype I] {X Y : Type} (E : X → Y → (I → F) → F) : Prop :=
  ∃ w : (I → F) → F, ∀ b : I ⊕ (I × I) → F,
    ∃ x y, ∀ z, E x y z = w z + b ⬝ᵥ feature z

def OneFrequency : Prop :=
  ∀ {I X Y : Type} [Fintype I] (E : X → Y → (I → F) → F) (a : (I → F) → ℝ),
    FullShifts E → (∀ x y, (∑ z, a z * phase (E x y z))^2 = 1) →
    ∃ z, (a z)^2 = 1 ∧ ∀ t, t ≠ z → a t = 0

def FullShiftProtocol : Prop :=
  ∀ {I U V X Y : Type} [Fintype I] [Fintype U] [Fintype V]
    (A : (I → F) → Matrix U V F) (u : X → U → F) (v : Y → V → F)
    (p : X → (I → F) → F) (q : Y → (I → F) → F) (s : ℕ) (a : (I → F) → ℝ),
    FullShifts (exponent A u v p q) → (∀ z, (A z).rank ≤ s) →
    ∀ f : X → Y → Bool,
    (∀ x y, sign (f x y) = ∑ z, a z * phase (exponent A u v p q x y z)) →
    Protocol f (s+2)

end LogRank.BinaryPencil
