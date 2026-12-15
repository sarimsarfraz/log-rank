module
public import LogRank.BinaryPencil.DegreeSpec

/-! Worst-case lower bounds for recovering the exponent as a whole, even with Bob-only output. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise


open Matrix

def phaseTable {I U V : Type} [Fintype U] [Fintype V] (A : (I → F) → Matrix U V F)
    (x : U → F) (y : V → F) (z : I → F) := x ⬝ᵥ (A z *ᵥ y)

/-- ks bits can be necessary at pointwise binary rank s. -/
def QuadraticLower : Prop :=
  ∀ k s : ℕ, ∃ A : (Fin k → F) → Matrix (Fin k × Fin s) (Fin k × Fin s) F,
    Quadratic A ∧ (∀ z, (A z).rank ≤ s) ∧ ∀ n, BobProtocol (phaseTable A) n → k*s ≤ n

/-- For d blocks of m parameters, m^d bits can be necessary already at rank one. -/
def PowerLower : Prop :=
  ∀ d m : ℕ, ∃ A : (Fin d × Fin m → F) → Matrix (Fin d → Fin m) Unit F,
    Degree d A ∧ (∀ z, (A z).rank ≤ 1) ∧ ∀ n, BobProtocol (phaseTable A) n → m^d ≤ n

end LogRank.BinaryPencil
