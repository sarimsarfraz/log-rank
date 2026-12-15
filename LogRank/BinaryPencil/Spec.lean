module
public import LogRank.RangeSpec
public import LogRank.OrderedSpec
public import Mathlib.Algebra.Field.ZMod

/-! Communication for bounded-rank binary matrix pencils and quadratic phases. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise


open Matrix Module
abbrev F := ZMod 2

variable {I U V X Y : Type}
variable [Fintype I] [Fintype U] [Fintype V]

def pencil (A : I → Matrix U V F) (z : I → F) := ∑ i, z i • A i

def forms (A : I → Matrix U V F) (x : U → F) (y : V → F) := fun i => x ⬝ᵥ (A i *ᵥ y)

def MatrixCompression : Prop :=
  ∀ {I U V : Type} [Fintype I] [Fintype U] [Fintype V] (A : I → Matrix U V F)
    (s : ℕ), (∀ z, (pencil A z).rank ≤ s) →
    ∃ (W : Submodule F (V → F)) (Z : Submodule F (U → F)),
      (∀ i, ∀ y ∈ W, A i *ᵥ y ∈ Z) ∧
      finrank F ((V → F) ⧸ W) + finrank F Z ≤ 2*s

/-- The transcript allows the parties to compute separate additive shares. -/
def Split (g : X → Y → I → F) (n : ℕ) : Prop :=
  ∃ (T : Type) (t : X → Y → T) (a : T → X → I → F) (b : T → Y → I → F),
    ValueProtocol t n ∧ ∀ x y i, a (t x y) x i + b (t x y) y i = g x y i

def ShareRecovery : Prop :=
  ∀ {I U V : Type} [Fintype I] [Fintype U] [Fintype V] (A : I → Matrix U V F)
    (s : ℕ), (∀ z, (pencil A z).rank ≤ s) → Split (forms A) (2*s)

def BobRecovery : Prop :=
  ∀ {I U V : Type} [Fintype I] [Fintype U] [Fintype V] (A : I → Matrix U V F)
    (s : ℕ), (∀ z, (pencil A z).rank ≤ s) →
    BobProtocol (forms A) (2*s + Fintype.card I)

/-- Both parties recover all coordinates. Leaves have values in the full output type. -/
def ListRecovery : Prop :=
  ∀ {I U V : Type} [Fintype I] [Fintype U] [Fintype V] (A : I → Matrix U V F)
    (s : ℕ), (∀ z, (pencil A z).rank ≤ s) →
    ValueProtocol (forms A) (2*s + 2*Fintype.card I)

/-- The two output vectors can cost twice their individual length even
for a rank-two pencil. -/
def ReadoutLower : Prop :=
  ∀ k : ℕ, ∃ A : Fin k → Matrix (Option (Fin k)) (Option (Fin k)) F,
    (∀ z, (pencil A z).rank ≤ 2) ∧ ∀ n, ValueProtocol (forms A) n → 2*k ≤ n

def diff {T : Type} [AddCommGroup T] (f : (I → F) → T) (d z : I → F) :=
  f (z+d) - f z - (f d - f 0)

/-- A binary polynomial has degree at most two if its second differences
are additive. This includes arbitrary affine terms. -/
def Quadratic {T : Type} [AddCommGroup T] (f : (I → F) → T) : Prop :=
  ∀ d z w, diff f d (z+w) = diff f d z + diff f d w

def poly {T : Type} [AddCommGroup T] [Module F T] (a : T) (b : I → T) (c : I → I → T)
    (z : I → F) := a + ∑ i, z i • (b i + ∑ j, z j • c i j)

def exponent (A : (I → F) → Matrix U V F)
    (u : X → U → F) (v : Y → V → F)
    (p : X → (I → F) → F) (q : Y → (I → F) → F) (x : X) (y : Y) (z : I → F) : F :=
  u x ⬝ᵥ (A z *ᵥ v y) + p x z + q y z

def phase (z : F) : ℝ := if z = 0 then 1 else -1

def cost (k s : ℕ) := (k+1)*(s+2) + k*(8*s + 2*k)

def RecoverQuadratic : Prop :=
  ∀ {I U V X Y : Type} [Fintype I] [Fintype U] [Fintype V]
    (A : (I → F) → Matrix U V F) (u : X → U → F) (v : Y → V → F)
    (p : X → (I → F) → F) (q : Y → (I → F) → F) (s : ℕ),
    Quadratic A → (∀ x, Quadratic (p x)) → (∀ y, Quadratic (q y)) →
    (∀ z, (A z).rank ≤ s) →
    ValueProtocol (exponent A u v p q) (cost (Fintype.card I) s)

def PhaseRank : Prop :=
  ∀ {I U V X Y : Type} [Fintype I] [Fintype U] [Fintype V] [Fintype Y]
    (A : (I → F) → Matrix U V F) (u : X → U → F) (v : Y → V → F)
    (p : X → (I → F) → F) (q : Y → (I → F) → F) (s : ℕ) (a : (I → F) → ℝ),
    (∀ z, (A z).rank ≤ s) →
    (Matrix.of fun x y => ∑ z, a z * phase (exponent A u v p q x y z)).rank ≤
      2^(Fintype.card I+s)

def PhaseProtocol : Prop :=
  ∀ {I U V X Y : Type} [Fintype I] [Fintype U] [Fintype V]
    (A : (I → F) → Matrix U V F) (u : X → U → F) (v : Y → V → F)
    (p : X → (I → F) → F) (q : Y → (I → F) → F) (s : ℕ) (a : (I → F) → ℝ),
    Quadratic A → (∀ x, Quadratic (p x)) → (∀ y, Quadratic (q y)) →
    (∀ z, (A z).rank ≤ s) →
    ∀ (f : X → Y → Bool) (b : Bool → ℝ), Function.Injective b →
    (∀ x y, b (f x y) = ∑ z, a z * phase (exponent A u v p q x y z)) →
    Protocol f (cost (Fintype.card I) s)

end LogRank.BinaryPencil
