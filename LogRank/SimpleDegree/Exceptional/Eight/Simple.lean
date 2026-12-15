module
public import LogRank.SimpleDegree.Exceptional.Eight.Count

/-! Simple roots of E₈ in the standard coordinate order. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Eight
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups


open Root

def simpleVec : Index → Coord :=
  ![![1,-1,-1,-1,-1,-1,-1,1],
    ![2,2,0,0,0,0,0,0],
    ![-2,2,0,0,0,0,0,0],
    ![0,-2,2,0,0,0,0,0],
    ![0,0,-2,2,0,0,0,0],
    ![0,0,0,-2,2,0,0,0],
    ![0,0,0,0,-2,2,0,0],
    ![0,0,0,0,0,-2,2,0]]

lemma simple_isRoot (i : Index) : IsRoot (simpleVec i) := by
  unfold IsRoot
  fin_cases i <;> decide

def simple (i : Index) : Root := ⟨simpleVec i,simple_isRoot i⟩

lemma neighboring : weight (simple 3) (simple 1) = -1 := by decide

abbrev Label := Index ⊕ Root

lemma dimension : Fintype.card Label = 248 := by
  rw [Fintype.card_sum,Root.card,Fintype.card_fin]

end LogRank.Exceptional.Eight
