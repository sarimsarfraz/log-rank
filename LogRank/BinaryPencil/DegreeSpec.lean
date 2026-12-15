module
public import LogRank.BinaryPencil.Spec

/-! Recovering a binary phase polynomial of any fixed degree. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise


variable {I T : Type} [AddCommGroup T]

def step (f : (I → F) → T) (d z : I → F) := f (z+d) - f z

/-- Repeated directional differences define the degree bound. -/
def Degree : ℕ → ((I → F) → T) → Prop
  | 0, f => ∀ z, f z = f 0
  | d+1, f => ∀ u, Degree d (step f u)

def degreeCost (d k s : ℕ) := 5 * 2^d * (k+1)^d * (k+s+1)

def RecoverAny : Prop :=
  ∀ {I U V X Y : Type} [Fintype I] [Fintype U] [Fintype V]
    (A : (I → F) → Matrix U V F) (u : X → U → F) (v : Y → V → F)
    (p : X → (I → F) → F) (q : Y → (I → F) → F) (d s : ℕ),
    Degree (d+1) A → (∀ x, Degree (d+1) (p x)) → (∀ y, Degree (d+1) (q y)) →
    (∀ z, (A z).rank ≤ s) →
    ValueProtocol (exponent A u v p q) (degreeCost d (Fintype.card I) s)

def PhaseAny : Prop :=
  ∀ {I U V X Y : Type} [Fintype I] [Fintype U] [Fintype V]
    (A : (I → F) → Matrix U V F) (u : X → U → F) (v : Y → V → F)
    (p : X → (I → F) → F) (q : Y → (I → F) → F) (d s : ℕ) (a : (I → F) → ℝ),
    Degree (d+1) A → (∀ x, Degree (d+1) (p x)) → (∀ y, Degree (d+1) (q y)) →
    (∀ z, (A z).rank ≤ s) →
    ∀ (f : X → Y → Bool) (b : Bool → ℝ), Function.Injective b →
    (∀ x y, b (f x y) = ∑ z, a z * phase (exponent A u v p q x y z)) →
    Protocol f (degreeCost d (Fintype.card I) s)

end LogRank.BinaryPencil
