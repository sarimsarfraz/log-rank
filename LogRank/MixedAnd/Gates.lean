module
public import LogRank.MixedAnd.Gates.Layers

/-!
# Query bound for a disjoint union of negative gates

A width-w disjoint DNF has positive fractional block sensitivity at
most w and negative fractional block sensitivity at most 2w-1.
For a disjoint union of their holes this gives 5w-2 on negative
inputs and 2w-1 on positive inputs. The latter bound by itself
suffices for the decision tree.
-/

@[expose] public section
noncomputable section
namespace LogRank.Gates
open scoped Classical

variable {I : Type} [Fintype I] {f : Cube I → Bool} {w d : ℕ}

theorem DisjointDNF.query_degree (h : DisjointDNF f w) (hw : 1 ≤ w) (hd : HasDegree f d) :
    Query f (w*d) :=
  (h.bounds hw).2.query hd

theorem DisjointDNF.query (h : DisjointDNF f w) (hw : 1 ≤ w) : Query f (w^2) := by
  simpa [sq] using h.query_degree hw h.degree

theorem NegativeGates.query_degree (h : NegativeGates f w) (hw : 1 ≤ w) (hd : HasDegree f d) :
    Query f ((2*w-1)*d) :=
  (h.bounds hw).2.query hd

theorem NegativeGates.query (h : NegativeGates f w) (hw : 1 ≤ w) :
    Query f ((2*w-1)*w) :=
  h.query_degree hw h.degree

/-- The bound stated in the negative-gates proposition. -/
theorem NegativeGates.proposition (h : NegativeGates f w) (hw : 1 ≤ w) :
    Query f ((5*w-2)*w) :=
  (h.query hw).mono (Nat.mul_le_mul_right _ (by omega))

end LogRank.Gates
