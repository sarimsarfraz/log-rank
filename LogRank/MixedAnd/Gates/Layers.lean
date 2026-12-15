module
public import LogRank.MixedAnd.Gates.Query

/-!
# Fixed-depth disjoint OR and negation trees

The depth parameter counts disjoint unions above the DNF leaves.
Negations are free. A bound on either one of the two colors is
enough for the query argument.
-/

@[expose] public section
noncomputable section
namespace LogRank.Gates
open Finset
open scoped Classical

inductive Layers {I : Type} (w : ℕ) : (Cube I → Bool) → ℕ → Prop
  | leaf (f : Cube I → Bool) (h : DisjointDNF f w) : Layers w f 0
  | neg (f : Cube I → Bool) (n : ℕ) (h : Layers w f n) :
      Layers w (fun x => !(f x)) n
  | union (f : Cube I → Bool) (n : ℕ) (J : Type) (K : Finset J)
      (G : J → Cube I → Bool) (h : DisjointOr f K G)
      (hd : ∀ j ∈ K, Layers w (G j) n) : Layers w f (n+1)

def rounds (w : ℕ) : ℕ → ℕ
  | 0 => w
  | n+1 => 3^n * (2*w-1)

variable {I : Type} {f : Cube I → Bool} {n w d : ℕ}

theorem Layers.degree (h : Layers w f n) : HasDegree f w := by
  induction h with
  | leaf _ h => exact h.degree
  | neg _ _ _ ih => exact negate ih
  | union _ _ _ _ _ h _ ih => exact h.degree ih

variable [DecidableEq I]

theorem Layers.bounds (h : Layers w f n) (hw : 1 ≤ w) :
    (∀ v, Bound f v (3^n * (2*w-1))) ∧ ∃ v, Bound f v (rounds w n) := by
  induction h with
  | leaf f h =>
    obtain ⟨h0,h1⟩ := h.bounds hw
    refine ⟨fun v => ?_,true,h1⟩
    cases v
    · simpa using h0
    exact h1.weaken (by simp; omega)
  | neg f n _ ih =>
    obtain ⟨h,v,hv⟩ := ih
    refine ⟨fun u => ?_,!v,hv.complement⟩
    simpa using (h (!u)).complement
  | union f n J K G h _ ih =>
    have h1 := h.positive fun j hj => (ih j hj).1 true
    have h0 := h.negative (fun j hj => (ih j hj).1 false) (fun j hj => (ih j hj).1 true)
    refine ⟨fun v => ?_,true,h1⟩
    rw [pow_succ,mul_assoc]
    cases v
    · exact h0.weaken (by ring_nf; omega)
    exact h1.weaken (by ring_nf; omega)

variable [Fintype I]

omit [DecidableEq I] in
theorem Layers.query_degree (h : Layers w f n) (hw : 1 ≤ w) (hd : HasDegree f d) :
    Query f (rounds w n * d) := by
  obtain ⟨v,hv⟩ := (h.bounds hw).2
  exact hv.query hd

omit [DecidableEq I] in
theorem Layers.query (h : Layers w f n) (hw : 1 ≤ w) : Query f (rounds w n * w) :=
  h.query_degree hw h.degree

end LogRank.Gates
