module
public import LogRank.RangeSpec

/-! Finite loopless multigraphs, their perfect matchings and affine objectives. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E X Y I : Type}


/-- Edges are labels, so parallel edges can have the same two endpoints. -/
structure Network (V E : Type) where
  ends : E → Finset V
  two : ∀ e, (ends e).card = 2

def vec (M : Finset E) (e : E) : ℝ := if e ∈ M then 1 else 0

variable [Fintype E]

def incident (G : Network V E) (v : V) : Finset E := univ.filter fun e => v ∈ G.ends e

def cut (G : Network V E) (S : Finset V) : Finset E :=
  univ.filter fun e => ((G.ends e) ∩ S).card = 1

def IsPerfect (G : Network V E) (M : Finset E) : Prop :=
  ∀ v, (M ∩ incident G v).card = 1

structure Admissible (G : Network V E) (x : E → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ x e
  degree : ∀ v, ∑ e ∈ incident G v, x e = 1
  odd : ∀ S : Finset V, Odd S.card → 1 ≤ ∑ e ∈ cut G S, x e

def points (G : Network V E) : Set (E → ℝ) :=
  {x | ∃ M, IsPerfect G M ∧ vec M = x}

def rank (G : Network V E) := finrank ℝ (Submodule.span ℝ (points G))

def Cubic (G : Network V E) : Prop :=
  (∀ v, (incident G v).card = 3) ∧
  ∃ M : Fin 3 → Finset E, (∀ i, IsPerfect G (M i)) ∧ ∀ e, ∃ i, e ∈ M i

def CubicBound : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Network V E),
    Cubic G → Fintype.card V ≤ 20 * rank G

def rainbow [Fintype V] (G : Network V E) (M : Fin 3 → Finset E) : Finset V :=
  univ.filter fun v => ((univ.biUnion M) ∩ incident G v).card = 3

def TripleBound : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Network V E)
    (M : Fin 3 → Finset E), (∀ i, IsPerfect G (M i)) → (rainbow G M).card ≤ 20 * rank G

def Score {b : ℕ} (G : Network V E) (f : Finset E → Fin (b+1)) : Prop :=
  ∃ (a : ℝ) (c : E → ℝ), ∀ M, IsPerfect G M → ((f M).val : ℝ) = a + ∑ e ∈ M, c e

end LogRank.Matching
