module
public import LogRank.PPTSites.Reduction

/-!
# Separable acceptance and symmetric extensions

A finite positive product decomposition is part of the statement. The
second effect only has to be positive, with no partial transpose constraint.
-/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C S I J K : Type} [Fintype A] [Fintype B] [Fintype C]
  [Fintype S] [Fintype I] [Fintype J] [Fintype K]

/-- An exact finite sum of positive product operators. -/
def SepPositive (M : Mat (A × B)) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (P : R → Mat A) (Q : R → Mat B),
    (∀ r, (P r).PosSemidef ∧ (Q r).PosSemidef) ∧ M = ∑ r, P r ⊗ₖ Q r

/-- Density matrix of a unit vector. -/
def ket (w : A → ℂ) (h : ∑ a, ‖w a‖ ^ 2 = 1) : State A where
  A := vecMulVec w (star w)
  psd := posSemidef_vecMulVec_self_star _
  tr := by
    simpa only [trace, diag_apply, vecMulVec_apply, Pi.star_apply, Complex.star_def,
      Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, Complex.ofReal_one] using
      congrArg Complex.ofReal h

variable [DecidableEq S]

abbrev Rest {i j : S} (h : i ≠ j) :=
  {x : {a : S // a ≠ i} // x ≠ ⟨j, h.symm⟩}

/-- Extract sites i and j in the prescribed order. -/
def pair (B : Type) {i j : S} (h : i ≠ j) : (B × B) × (Rest h → B) ≃ (S → B) :=
  ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr
    (Equiv.funSplitAt (⟨j, h.symm⟩ : {a : S // a ≠ i}) B).symm)).trans
      (Equiv.funSplitAt i B).symm

omit [Fintype B] [Fintype S] in
lemma pair_symm {i j : S} (h : i ≠ j) (z : S → B) :
    (pair B h).symm z = ((z i, z j), fun x => z x.1.1) := rfl

/-- Every two-site marginal of the pure symmetric extension scores one. -/
def Perfect (M : Mat (B × B)) (w : (S → B) → ℂ) (hw : ∑ x, ‖w x‖ ^ 2 = 1) : Prop :=
  ∀ i j : S, ∀ hij : i ≠ j, (M * ((ket w hw).retain (pair B hij)).A).trace.re = 1

/-- The separated upper bound holds even for mixed local states. -/
def Example (k d : ℕ) (p : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (w : (Fin k → B) → ℂ) (M : Mat (B × B)),
    Fintype.card B = d ∧
    (∀ (σ : Equiv.Perm (Fin k)) (s : Fin k → B), w (s ∘ σ) = w s) ∧
    M.PosSemidef ∧ (1 - M).PosSemidef ∧ SepPositive M ∧
    (∀ α β : State B, score M α β ≤ p) ∧
    ∃ hw : ∑ x, ‖w x‖ ^ 2 = 1, Perfect M w hw

end LogRank.PPT.Wedge
