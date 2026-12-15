module

public import LogRank.TransversalEnergy.Spec

/-!
# Odd maximal terms and their parity shadow
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

/-- An integral bit polynomial taking the values 0 and 1, with
degree bounded by d on a specified subcube. -/
def BitPolynomial (S : Finset X) (b : Finset X → ℤ) (d : ℕ) : Prop :=
  (∀ Z ⊆ S, (∑ U ∈ Z.powerset, b U) = 0 ∨ (∑ U ∈ Z.powerset, b U) = 1) ∧
  ∀ U ⊆ S, b U ≠ 0 → U.card ≤ d

/-- The odd degree-d monomials after normalization to outputs 0 and 1. -/
def oddTerms (S : Finset X) (b : Finset X → ℤ) (d : ℕ) :=
  (S.powersetCard d).filter fun U => ¬ (2 : ℤ) ∣ b U

/-- Every nonempty subset with an odd number of odd extensions costs
one unit. Each even nonzero maximal coefficient costs four more. -/
def ParityBound : Prop :=
  ∀ {X : Type} (S : Finset X) (b : Finset X → ℤ) (d : ℕ),
    1 ≤ d → BitPolynomial S b d →
    let E := oddTerms S b d
    let M := (S.powersetCard d).filter fun U => b U ≠ 0
    let H := S.powerset.filter fun V => V.Nonempty ∧ Odd (extensions E V)
    H.card + 4 * (M \ E).card ≤ 4^(d-1)

/-- Any admissible parity pattern on the top layer must be far from
the full transversal family, even allowing additional top terms. -/
def ParityDistance : Prop :=
  ∀ {I X : Type} [Fintype I] [Nonempty I] (a : I → Fin 3 → X),
    Function.Injective (Function.uncurry a) →
    ∀ (b : Finset X → ℤ), BitPolynomial (ground a) b (Fintype.card I) →
    let d := Fintype.card I
    let F := univ.image (word a)
    let E := oddTerms (ground a) b d
    4^d - 1 ≤ 4^(d-1) + ((E \ F) ∪ (F \ E)).card * (2^d - 1)

/-- Pure transversal support modulo two is impossible in every
positive degree. All other degree-d coefficients may be arbitrary
even integers. -/
def OddObstruction : Prop :=
  ∀ {I X : Type} [Fintype I] [Nonempty I] (a : I → Fin 3 → X),
    Function.Injective (Function.uncurry a) →
    ∀ (b : Finset X → ℤ), BitPolynomial (ground a) b (Fintype.card I) →
    (∀ U ⊆ ground a, U.card = Fintype.card I →
      (¬ ∃ x : I → Fin 3, U = word a x) → (2 : ℤ) ∣ b U) →
    ∃ x : I → Fin 3, (2 : ℤ) ∣ b (word a x)

/-- Equal positive magnitudes, arbitrary signs and no further top
terms on the specified subcube. Output levels need not be prescribed. -/
def EqualNine : Prop :=
  ∀ {I X : Type} [Fintype I] [Nonempty I] (a : I → Fin 3 → X),
    Fintype.card I ≤ 9 → Function.Injective (Function.uncurry a) →
    ∀ (c : Finset X → ℝ) (lo hi : ℝ),
    (∀ Z ⊆ ground a, value c Z = lo ∨ value c Z = hi) →
    (∀ U ⊆ ground a, c U ≠ 0 → U.card ≤ Fintype.card I) →
    (∀ U ⊆ ground a, c U ≠ 0 → U.card = Fintype.card I → ∃ x, U = word a x) →
    ¬ ∃ t : ℝ, 0 < t ∧ ∀ x, |c (word a x)| = t

end LogRank.Transversal
