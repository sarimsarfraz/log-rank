module
public import LogRank.MixedAnd.PrivateDegree.Spec

/-!
# Disjoint Boolean gates and ordinary bit queries

A packing may use any finite index set, allowing repeated blocks.
Its weights are real. Every coordinate receives at most one unit of
weight. This permits retaining the original indices when blocks are
shrunk or restricted.
-/

@[expose] public section
noncomputable section
namespace LogRank.Gates
open Finset
open scoped Classical

abbrev Cube (I : Type) := I → Bool

/-- A deterministic decision tree that reads one input bit at each
branch. The natural number is a worst-case depth bound. -/
inductive Query {I : Type} : (Cube I → Bool) → ℕ → Prop
  | leaf (v : Bool) (n : ℕ) : Query (fun _ => v) n
  | ask (i : I) (F : Bool → Cube I → Bool) (n : ℕ)
      (child : ∀ v, Query (F v) n) : Query (fun x => F (x i) x) (n+1)

variable {I A J : Type}

def DisjointOr (f : Cube I → Bool) (K : Finset J) (g : J → Cube I → Bool) :=
  ∀ x, (f x = true ↔ ∃ j ∈ K, g j x = true) ∧
    ∀ j ∈ K, ∀ k ∈ K, g j x = true → g k x = true → j = k

def Term (g : Cube I → Bool) (w : ℕ) :=
  ∃ S : Finset I, S.card ≤ w ∧ ∃ v : Cube I, ∀ x, g x = true ↔ ∀ i ∈ S, x i = v i

def DisjointDNF (f : Cube I → Bool) (w : ℕ) :=
  ∃ (J : Type) (K : Finset J) (g : J → Cube I → Bool),
    DisjointOr f K g ∧ ∀ j ∈ K, Term (g j) w

/-- A disjoint union of holes of disjoint width-w DNFs. -/
def NegativeGates (f : Cube I → Bool) (w : ℕ) :=
  ∃ (J : Type) (K : Finset J) (g : J → Cube I → Bool),
    DisjointOr f K g ∧ ∀ j ∈ K, DisjointDNF (fun x => !(g j x)) w

variable [DecidableEq I]

def flip (x : Cube I) (S : Finset I) (i : I) := if i ∈ S then !(x i) else x i

structure Packing (f : Cube I → Bool) (x : Cube I) (K : Finset A)
    (L : A → Finset I) (w : A → ℝ) : Prop where
  nonneg : ∀ a ∈ K, 0 ≤ w a
  through : ∀ i, (∑ a ∈ K with i ∈ L a, w a) ≤ 1
  active : ∀ a ∈ K, f (flip x (L a)) ≠ f x

/-- A one-sided upper bound on fractional block sensitivity. -/
def Bound (f : Cube I → Bool) (v : Bool) (k : ℕ) :=
  ∀ x, f x = v → ∀ (A : Type) (K : Finset A) (L : A → Finset I) (w : A → ℝ),
    Packing f x K L w → (∑ a ∈ K, w a) ≤ k

/-- Incoming flips to a positive input occupy S. Charge only further
sensitive blocks disjoint from these coordinates. -/
def Fresh (f : Cube I → Bool) (k : ℕ) :=
  ∀ x S, f x = false → f (flip x S) = true →
    ∀ (A : Type) (K : Finset A) (L : A → Finset I) (w : A → ℝ),
    Packing f (flip x S) K L w → (∀ a ∈ K, Disjoint (L a) S) → (∑ a ∈ K, w a) ≤ k

end LogRank.Gates
