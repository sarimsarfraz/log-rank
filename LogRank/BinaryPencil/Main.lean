module
public import LogRank.BinaryPencil.Strict
public import LogRank.BinaryPencil.Sharp
public import LogRank.BinaryPencil.Lower
public import LogRank.BinaryPencil.Optimal
public import LogRank.BinaryPencil.Sidon
public import LogRank.BinaryPencil.Collision
public import LogRank.Products.Protocol

/-! Real rank and deterministic communication for quadratic pencils. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise

variable {I U V X Y : Type} [Fintype I] [Fintype U] [Fintype V]


/-- A direct rank scale and its quadratic communication upper bound.
No lower bound on real rank is assumed or obtained. -/
theorem quadratic_phase [Fintype Y]
    (A : (I → F) → Matrix U V F) (u : X → U → F) (v : Y → V → F)
    (p : X → (I → F) → F) (q : Y → (I → F) → F) (s : ℕ) (a : (I → F) → ℝ)
    (h : Quadratic A) (hp : ∀ x, Quadratic (p x)) (hq : ∀ y, Quadratic (q y))
    (hs : ∀ z, (A z).rank ≤ s)
    (f : X → Y → Bool) (b : Bool → ℝ) (hb : Function.Injective b)
    (hf : ∀ x y, b (f x y) = ∑ z, a z * phase (exponent A u v p q x y z)) :
    (Matrix.of fun x y => b (f x y)).rank ≤ 2^(Fintype.card I+s) ∧
    Protocol f (5*(1+Fintype.card I+s)^2) := by
  refine ⟨?_, (phase_protocol A u v p q s a h hp hq hs f b hb hf).mono (cost_upper _ _)⟩
  simp_rw [hf]
  exact phase_rank A u v p q s a hs

end LogRank.BinaryPencil
