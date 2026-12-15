module
public import LogRank.InverseProduct.Spec

/-! The symmetric inverse monoid on a finite set, with the right input acting first. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise


/-- A map with values in an option type. Its inverse graph is stored explicitly
and is uniquely determined by the forward map. -/
structure Rook (X : Type) where
  run : X → Option X
  back : X → Option X
  graph : ∀ x y, run x = some y ↔ back y = some x

namespace Rook
variable {X : Type}

lemma by_some {u v : Option X} (h : ∀ z, u = some z ↔ v = some z) : u = v := by
  cases u with
  | some x => exact ((h x).mp rfl).symm
  | none =>
    cases v with
    | some y => exact (h y).mpr rfl
    | none => rfl

@[ext] lemma ext {p q : Rook X} (h : ∀ x, p.run x = q.run x) : p = q := by
  have he : p.back = q.back := funext fun y =>
    by_some fun x => by rw [← p.graph,← q.graph,h]
  have hf := funext h
  cases p
  cases q
  congr

instance [Fintype X] : Fintype (Rook X) :=
  Fintype.ofInjective run (fun _ _ h => ext (congrFun h))

lemma injective {p : Rook X} {x y z : X}
    (hx : p.run x = some z) (hy : p.run y = some z) : x = y :=
  Option.some.inj (((p.graph _ _).mp hx).symm.trans ((p.graph _ _).mp hy))

instance : One (Rook X) := ⟨⟨some,some,fun _ _ => eq_comm⟩⟩

instance : Mul (Rook X) where
  mul p q := {
    run := fun x => (q.run x).bind p.run
    back := fun x => (p.back x).bind q.back
    graph := by
      intro x y
      rw [Option.bind_eq_some_iff,Option.bind_eq_some_iff]
      exact exists_congr fun z => by rw [p.graph,q.graph,and_comm] }

@[simp] lemma run_one (x : X) : (1 : Rook X).run x = some x := rfl
lemma run_mul (p q : Rook X) (x : X) : (p*q).run x = (q.run x).bind p.run := rfl

instance : Monoid (Rook X) where
  one_mul p := by ext x; rw [run_mul]; cases p.run x <;> rfl
  mul_one p := by ext x; rfl
  mul_assoc p q s := by
    ext x
    rw [run_mul,run_mul p,run_mul q]
    cases s.run x <;> rfl

instance : StarMul (Rook X) where
  star p := ⟨p.back,p.run,fun x y => (p.graph y x).symm⟩
  star_mul _ _ := rfl
  star_involutive _ := rfl

lemma star_run (p : Rook X) (x y : X) :
    (star p).run x = some y ↔ p.run y = some x := (p.graph _ _).symm

/-- The rank is the full real sign matrix rank. -/
def Bound : Prop :=
  ∀ (X : Type) [Fintype X] (f : Rook X → Bool),
    ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
      (k:ℝ) ≤ Real.exp (3000 * 10^23 * Real.log (2+((table f).rank:ℝ))^(2/3:ℝ))

end Rook

end LogRank.InverseProduct
