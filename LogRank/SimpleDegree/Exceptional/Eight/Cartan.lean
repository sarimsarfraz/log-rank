module
public import LogRank.SimpleDegree.Exceptional.Eight.Simple

/-! The eight simple roots have the expected Cartan data. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Eight
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups


open Root

def cartan : Matrix Index Index ℤ :=
  !![2,0,-1,0,0,0,0,0;
    0,2,0,-1,0,0,0,0;
    -1,0,2,-1,0,0,0,0;
    0,-1,-1,2,-1,0,0,0;
    0,0,0,-1,2,-1,0,0;
    0,0,0,0,-1,2,-1,0;
    0,0,0,0,0,-1,2,-1;
    0,0,0,0,0,0,-1,2]

theorem cartan_entry (i j : Index) : weight (simple i) (simple j) = cartan i j := by
  fin_cases i <;> fin_cases j <;> decide

end LogRank.Exceptional.Eight
