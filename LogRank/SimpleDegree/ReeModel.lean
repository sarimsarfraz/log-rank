module
public import LogRank.SimpleDegree.Twisted

/-! Small Ree groups in degree seven. Matrix convention of Bäärnhielm, equations (3.1)–(3.6). -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open Subgroup
open scoped Matrix

variable {F : Type} [Field F]


open Matrix Twisted

namespace Ree

variable (θ : F →+* F)

def alpha (x : F) : GeneralLinearGroup (Fin 7) F :=
  let y := θ x
  upper !![1, y, 0, 0, -(y^3*x), -(y^3*x^2), y^4*x^2;
    0, 1, x, y*x, -(y^2*x), 0, -(y^3*x^2);
    0, 0, 1, y, -y^2, 0, y^3*x;
    0, 0, 0, 1, y, 0, 0;
    0, 0, 0, 0, 1, -x, y*x;
    0, 0, 0, 0, 0, 1, -y;
    0, 0, 0, 0, 0, 0, 1]
    (by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | simp_all)
    (by intro i; fin_cases i <;> rfl)

def beta (x : F) : GeneralLinearGroup (Fin 7) F :=
  let y := θ x
  upper !![1, 0, -y, 0, -x, 0, -(y*x);
    0, 1, 0, y, 0, -y^2, 0;
    0, 0, 1, 0, 0, 0, x;
    0, 0, 0, 1, 0, y, 0;
    0, 0, 0, 0, 1, 0, y;
    0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 1]
    (by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | simp_all)
    (by intro i; fin_cases i <;> rfl)

def gamma (x : F) : GeneralLinearGroup (Fin 7) F :=
  let y := θ x
  upper !![1, 0, 0, -y, 0, -x, -y^2;
    0, 1, 0, 0, -y, 0, x;
    0, 0, 1, 0, 0, y, 0;
    0, 0, 0, 1, 0, 0, -y;
    0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 1]
    (by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | simp_all)
    (by intro i; fin_cases i <;> rfl)

def diagonalEntries (c : Fˣ) : Fin 7 → F :=
  let y := θ c
  ![y, c/y, y^2/c, 1, c/y^2, y/c, y⁻¹]

def diagonalGenerator (c : Fˣ) : GeneralLinearGroup (Fin 7) F :=
  torus (diagonalEntries θ c) (by
    intro i
    fin_cases i <;> simp [diagonalEntries])

def matrixGroup : Subgroup (GeneralLinearGroup (Fin 7) F) :=
  Subgroup.closure (Set.range (alpha θ) ∪ Set.range (beta θ) ∪ Set.range (gamma θ) ∪
    Set.range (diagonalGenerator θ) ∪ {reversal 7 (-1 : F) (by simp)})

lemma gamma_mem (x : F) : gamma θ x ∈ matrixGroup θ :=
  Subgroup.subset_closure (Or.inl (Or.inl (Or.inr ⟨x,rfl⟩)))

lemma diagonal_mem (c : Fˣ) : diagonalGenerator θ c ∈ matrixGroup θ :=
  Subgroup.subset_closure (Or.inl (Or.inr ⟨c,rfl⟩))

end Ree

/-- Small Ree group over characteristic three. The standard defining
field has size 3^(2m+1). -/
def smallReeGroup (F : Type) [Field F] [CharP F 3] (m : ℕ) :
    Subgroup (GeneralLinearGroup (Fin 7) F) :=
  Ree.matrixGroup (iterateFrobenius F 3 m)

end LogRank.SimpleDegree
