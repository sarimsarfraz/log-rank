module

public import LogRank.Transversal.Spec

/-!
# Parity strengthening of the support bound for maximal monomials
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

/-- The supporting sets of the degree-d terms, on the given subcube. -/
def maximal (c : Finset X → ℝ) (S : Finset X) (d : ℕ) : Finset (Finset X) :=
  (S.powersetCard d).filter fun U => c U ≠ 0

/-- Ordinary bound on the number of maximal monomials. -/
def MaximalBound : Prop :=
  ∀ {X : Type} (S : Finset X) (c : Finset X → ℝ) (lo hi : ℝ) (d : ℕ), 1 ≤ d →
    (∀ Z ⊆ S, value c Z = lo ∨ value c Z = hi) →
    (∀ U ⊆ S, c U ≠ 0 → U.card ≤ d) →
    (maximal c S d).card ≤ 4^(d-1)

/-- Number of designated terms containing V. -/
def extensions (E : Finset (Finset X)) (V : Finset X) : ℕ :=
  (E.filter fun U => V ⊆ U).card

/-- Choose a family E of degree-d terms and a family H of k-subsets,
where 0 < k < d. Suppose every set outside E of size at most d
contains at most b members of H. Charge three extra units to each
member of H with an odd number of extensions in E. -/
def ShadowBound : Prop :=
  ∀ {X : Type} (S : Finset X) (c : Finset X → ℝ) (lo hi : ℝ) (d k b : ℕ),
    0 < k → k < d → (∀ Z ⊆ S, value c Z = lo ∨ value c Z = hi) →
    (∀ U ⊆ S, c U ≠ 0 → U.card ≤ d) →
    ∀ E ⊆ maximal c S d, ∀ H ⊆ S.powersetCard k,
      (∀ U ⊆ S, U.card ≤ d → U ∉ E → (H.filter fun V => V ⊆ U).card ≤ b) →
      (∑ V ∈ H, (extensions E V + 3 * (extensions E V % 2))) ≤
        max (d.choose k) (3*b) * 4^(d-1)

/-- No full transversal support on up to seven triples, with unrestricted
coefficient signs and no exclusion of other degree-d monomials. -/
def Seven : Prop :=
  ∀ {I X : Type} [Fintype I] [Nonempty I] (a : I → Fin 3 → X),
    Fintype.card I ≤ 7 → Function.Injective (Function.uncurry a) →
    ∀ (c : Finset X → ℝ) (lo hi : ℝ),
    (∀ Z ⊆ ground a, value c Z = lo ∨ value c Z = hi) →
    (∀ U ⊆ ground a, c U ≠ 0 → U.card ≤ Fintype.card I) →
    ∃ x : I → Fin 3, c (word a x) = 0

end LogRank.Transversal
