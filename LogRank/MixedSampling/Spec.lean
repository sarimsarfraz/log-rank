module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card

/-!
# A deterministic obstruction to smooth weighted choices of sensitive sets
-/

@[expose] public section
noncomputable section
namespace LogRank.MixedSampling
open Finset
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

def M (d : ℕ) := 100 * d ^ 2

def t (d : ℕ) := 10 * d * M d

def Difference (S : Finset (Finset I)) (k : ℕ) (D : Finset I) : Prop :=
  ∃ s ∈ S, ∃ A : Finset (Finset I), A ⊆ S ∧ A.card ≤ k ∧ D = s \ A.biUnion id ∧ D.Nonempty

def value (S : Finset (Finset I)) (c : Finset I → ℝ) (b : ℝ) (Z : Finset I) :=
  b + ∑ U ∈ S with U ⊆ Z, c U

def Obstruction : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (d r : ℕ), 1 ≤ d → r ≤ 2 ^ d →
  ∀ S : Finset (Finset I), S.card ≤ r →
  ∀ Good : List (Finset I) → Prop, Good [] →
  (∀ L, Good L → L.length < t d →
    ∃ (B : Finset (Finset I)) (w : Finset I → ℕ) (a : Finset I → Finset I),
      0 < ∑ u ∈ B, w u ∧
      (∀ u ∈ B, a u ∈ S ∧ a u ⊆ u ∧ Good (a u :: L)) ∧
      (∀ D, Difference S (t d) D → M d * (∑ u ∈ B with D ⊆ u, w u) ≤ ∑ u ∈ B, w u)) →
  (∀ L, Good L → L.length = t d →
    ∃ (c : Finset I → ℝ) (b : ℝ),
      (∀ Z ⊆ L.toFinset.biUnion id, value S c b Z = 0 ∨ value S c b Z = 1) ∧
      (∀ A ∈ L, value S c b A ≠ value S c b ∅)) →
  False

end LogRank.MixedSampling
