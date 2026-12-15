module
public import LogRank.Range.Trees
public import LogRank.MixedAnd.Linear

/-!
# Privately selected functions on a product

The alphabet is allowed to vary by coordinate. A block is sensitive
when some change confined to that block alters the output. The function
whose block sensitivity we control can depend on both private inputs.
-/

@[expose] public section
noncomputable section
namespace LogRank.PrivateDegree
open Finset
open scoped Classical

variable {I A X Y : Type} {T : I → Type} [Fintype I]

def Separated (L : A → Finset I) (B : Finset A) : Prop :=
  ∀ a ∈ B, ∀ a' ∈ B, a ≠ a' → Disjoint (L a) (L a')

def change (u v : ∀ i, T i) : Finset I := univ.filter fun i => u i ≠ v i

@[simp] lemma mem_change {u v : ∀ i, T i} {i : I} : i ∈ change u v ↔ u i ≠ v i := by
  simp [change]

def Sensitive (f : (∀ i, T i) → Bool) (z : ∀ i, T i) (S : Finset I) : Prop :=
  ∃ u, change z u ⊆ S ∧ f u ≠ f z

def Packed (f : (∀ i, T i) → Bool) (z : ∀ i, T i) (R : Finset I)
    (B : Finset (Finset I)) : Prop :=
  Separated id B ∧ ∀ S ∈ B, S ⊆ R ∧ Sensitive f z S

def BS (f : (∀ i, T i) → Bool) (b : ℕ) : Prop :=
  ∀ z B, Packed f z univ B → B.card ≤ b

def bit (v : Bool) : ℝ := if v then 1 else 0

/-- A sum of terms, each depending on at most d coordinates.
No group or common set of terms among the slices is required. -/
def Degree (f : (∀ i, T i) → Bool) (d : ℕ) : Prop :=
  ∃ (m : ℕ) (g : Fin m → (∀ i, T i) → ℝ),
    (∀ z, bit (f z) = ∑ j, g j z) ∧
    ∀ j, ∃ S : Finset I, S.card ≤ d ∧
      ∀ u v, (∀ i ∈ S, u i = v i) → g j u = g j v

/-- Counting public signed slices by the dimension of their joint span. -/
def jointWidth (F : (∀ i, T i) → X → Y → Bool) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ
    (Set.range fun z => fun p : X × Y => sign (F z p.1 p.2)))

def allowance (l d : ℕ) := 2*l*d^2

def cost (b C c u : ℕ) := (2*b+1) * (C + allowance b b * c + 6*b^2*(u + 2*C + 2)^2)

def explicitBits (T : I → Type) [∀ i, Fintype (T i)] (b : ℕ) :=
  b * Nat.clog 2 (Fintype.card (Σ i, T i) + 1)

def spanBits (D b : ℕ) :=
  Nat.clog 2 (D+1) + b * Nat.clog 2 (allowance b b + 1)

end LogRank.PrivateDegree
