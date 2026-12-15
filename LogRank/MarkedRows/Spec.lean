module
public import LogRank.MarkedRows.Strong

/-!
# Marked output records

Each marked slot retains its original index and its input value.
The record always includes the output label. Excessive arity is
represented by an empty slot set. A list book is indexed by the
marked set alone.
-/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Entropy Entropy.Law MonoidRows Heat Finset Real
open scoped Classical

abbrev Record (I A : Type) := A × Finset (I × A)

variable {I A : Type}

def graph (s : Finset I) (x : I → A) : Finset (I × A) :=
  s.image fun i => (i,x i)

def marks (D : ℕ) (s : Finset I) (x : I → A) : Finset (I × A) :=
  if s.card ≤ D then graph s x else ∅

variable [Fintype I] [DecidableEq I] [Fintype A]

def record [AddCommMonoid A] (η : Law A) (K : ℝ) (D : ℕ)
    (t : (I → A) × (I → A)) (j : I) : Record I A :=
  (t.2 j,marks D (J η K t.1 (t.2 j)) t.1)

/-- All ordered pairs in a list have the prescribed sum. -/
structure PairList [AddCommMonoid A] (η : Law A) (K : ℝ) (D : ℕ)
    (B : A → Finset (A × A)) : Prop where
  same : ∀ h, ∀ z ∈ B h, z.1 + z.2 = h
  card : ∀ h, ((B h).card:ℝ) ≤ exp ((D:ℝ)/1000)
  miss : (η.joint fun _ => η).prob (fun z => z ∉ B (z.1+z.2)) ≤ 3 * K ^ (-(1/100:ℝ))

def listed (book : Finset (I × A) → Finset A) (w : Record I A) : Prop :=
  w.1 ∈ book w.2

structure GoodBook [AddCommMonoid A] (η : Law A) (K L : ℝ) (D : ℕ)
    (book : Finset (I × A) → Finset A) : Prop where
  card : ∀ U, ((book U).card:ℝ) ≤ exp (L/10)
  size : ∀ w, listed book w → w.2.card ≤ D
  miss : ∀ j : I,
    (draw η I).prob (fun t => ¬ listed book (record η K D t j)) ≤ exp (-L/4)
  recover : ∃ rec : A → A → Finset (I × A) → Record I A × Record I A, ∀ j k : I,
    (draw η I).prob (fun t =>
      let r := record η K D t j
      let s := record η K D t k
      rec r.1 s.1 (r.2 ∪ s.2) ≠ (r,s)) ≤ exp (-85*(D:ℝ))

variable {Ω B : Type} [Fintype Ω] [Fintype B]

def Exchangeable (ν : Law Ω) (R : Ω → I → B) : Prop :=
  ∀ σ : Equiv.Perm I, ν.push (fun t => R t ∘ σ) = ν.push R

/-- A conditional pair of records and the pruned mass of their
one-record marginal. The index sets do not depend on the sample. -/
structure Balanced (ν : Law Ω) (R : Ω → I → B) (label : B → A) (η : Law A)
    (D : ℕ) (L : ℝ) (s : Finset I) (j k : I) : Prop where
  left : j ∉ s
  right : k ∉ s
  distinct : j ≠ k
  same : ∀ x, 0 < ν x →
    (posterior ν (view R s) x).push (fun y => R y j) =
      (posterior ν (view R s) x).push (fun y => R y k)
  close : ν.E (fun x =>
    let p := posterior ν (view R s) x
    let α := p.push (fun y => (R y j,R y k))
    let q := p.push (fun y => R y j)
    ∑ z : B × B, |α z - q z.1 * q z.2|) ≤ exp (-23*(D:ℝ))
  prune : ν.E (fun x =>
    let q := (posterior ν (view R s) x).push (fun y => R y j)
    q.prob (fun b => exp L * η (label b) < q.push label (label b))) ≤ exp (-45*(D:ℝ))

end LogRank.MarkedRows
