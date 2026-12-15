module
public import LogRank.SimpleDegree.Exceptional.Ree.Data
public import LogRank.SimpleDegree.Exceptional.Ree.Coordinates

/-! Finite sparse matrix identities for the graph-field construction. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Ree
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups


open Sparse

/-- The four coefficients of
\((1+tP+t^2Q) S=(S+tM+t^2N)(1+tP+t^2Q)\).
The degree-zero coefficient is automatic. -/
def valid (P Q S M N : Rows) : Bool :=
  vanishes (prod P S ++ (prod S P ++ M)) &&
  vanishes (prod Q S ++ ((prod S Q ++ prod M P) ++ N)) &&
  vanishes (prod M Q ++ prod N P) &&
  vanishes (prod N Q)

def baseTest (i : R) (j : I) : Bool :=
  valid (first i) (second i) (base j)
    (select base (first i) j) (select base (second i) j)

def raisedTest (i : R) (j : I) : Bool :=
  valid (first i) (second i) (raised j)
    (select raised (mateFirst i) j ++ select base (extra i) j)
    (select raised (mateSecond i) j)

def coordTest (i j : I) : Bool :=
  hits (base j) (testRows i) % 2 == 0 &&
  hits (raised j) (testRows i) % 2 == (if i = j then 1 else 0)

theorem base_valid : ∀ i j, baseTest i j = true := by decide

theorem raised_valid : ∀ i j, raisedTest i j = true := by decide

theorem coord_valid : ∀ i j, coordTest i j = true := by decide

end LogRank.Exceptional.Ree

