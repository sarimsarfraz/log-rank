module
public import LogRank.SimpleDegree.Twisted

/-! Suzuki generators in degree four. Matrix convention of Breuillard, Green and Tao, Definition 3.1. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open Subgroup
open scoped Matrix

variable {F : Type} [Field F]


open Matrix Twisted

namespace Suzuki

variable (θ : F →+* F)

/-- Unipotent generators. -/
def U (a b : F) : GeneralLinearGroup (Fin 4) F :=
  lower !![1, 0, 0, 0;
    a, 1, 0, 0;
    a * θ a + b, θ a, 1, 0;
    a^2 * θ a + a*b + θ b, b, a, 1]
    (by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | simp_all)
    (by intro i; fin_cases i <;> rfl)

def diagonalEntries (c : Fˣ) : Fin 4 → F :=
  ![θ c * c, c, (c:F)⁻¹, (c:F)⁻¹ * (θ c)⁻¹]

/-- The split torus. -/
def D (c : Fˣ) : GeneralLinearGroup (Fin 4) F :=
  torus (diagonalEntries θ c) (by
    intro i
    fin_cases i <;> simp [diagonalEntries])

/-- The matrix generators in relative rank one, with the Frobenius
twist supplied as a ring homomorphism. -/
def matrixGroup : Subgroup (GeneralLinearGroup (Fin 4) F) :=
  Subgroup.closure ({g | ∃ a b, g = U θ a b} ∪ Set.range (D θ) ∪
    {reversal 4 (1 : F) (by simp)})

lemma U_mem (a b : F) : U θ a b ∈ matrixGroup θ :=
  Subgroup.subset_closure (Or.inl (Or.inl ⟨a,b,rfl⟩))

lemma D_mem (c : Fˣ) : D θ c ∈ matrixGroup θ :=
  Subgroup.subset_closure (Or.inl (Or.inr ⟨c,rfl⟩))

end Suzuki

/-- Suzuki group over a field of characteristic two. The intended
field size is 2^(2m+1), recorded in the order theorem. -/
def suzukiGroup (F : Type) [Field F] [CharP F 2] (m : ℕ) :
    Subgroup (GeneralLinearGroup (Fin 4) F) :=
  Suzuki.matrixGroup (iterateFrobenius F 2 (m+1))

end LogRank.SimpleDegree
