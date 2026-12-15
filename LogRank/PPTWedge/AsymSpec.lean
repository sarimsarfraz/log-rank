module
public import LogRank.PPTWedge.AmplifyMax
public import LogRank.PPTWedge.TwoSided
public import LogRank.PPTSites.One

/-! A single distinguished triple against k interchangeable pairs. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


/-- The accepting effect has product optimum exactly two thirds. The
optimum is achieved by vectors from the given local bases. -/
def OneSided (k : ℕ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : DecidableEq A) (_ : DecidableEq B)
    (w : A × (Fin k → B) → ℂ) (M : Mat (A × B)),
    Fintype.card A = (2 * k + 3).choose 3 ∧ Fintype.card B = (2 * k + 3).choose 2 ∧
    (∀ (σ : Perm (Fin k)) (z : A × (Fin k → B)), w (Site.reorder σ z) = w z) ∧
    M.PosSemidef ∧ (1 - M).PosSemidef ∧ SepPositive M ∧
    (∀ α β, score M α β ≤ 2 / 3) ∧ hSep M = 2 / 3 ∧
    (∃ (a : A) (b : B), score M (atom a) (atom b) = 2 / 3) ∧
    ∃ hw : ∑ x, ‖w x‖ ^ 2 = 1, Site.Symmetric (ket w hw) ∧
      ∀ i : Fin k, (M * (Site.one (ket w hw) i).A).trace.re = 1

namespace Asym

abbrev Letters (S : Type) := Fin 3 ⊕ (S × Fin 2)
abbrev Three (H : Type) := Space (Fin 3) H
abbrev Two (H : Type) := Space (Fin 2) H

def three (H : Type) : TripleWith H Unit ≃ (Fin 3 → H) where
  toFun x := ![x.1.1, x.1.2, x.2.1]
  invFun f := ((f 0, f 1), (f 2, ()))
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

def two (H : Type) : (Double H × Unit) ≃ (Fin 2 → H) where
  toFun x := ![x.1.1, x.1.2]
  invFun f := ((f 0, f 1), ())
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

def test (H : Type) [Fintype H] [DecidableEq H] : Mat (Three H × Two H) :=
  effect (embed (three H)) (embed (two H))

variable {H : Type}

lemma alternating_three : AltColumns (embed (three H)) := by
  rintro ⟨⟨⟩,b⟩
  constructor
  · intro i j k
    have h : three H ((i,j),(k,())) = three H ((j,i),(k,())) ∘ Equiv.swap 0 1 := by
      funext a
      fin_cases a <;> rfl
    have he := embed_perm (three H) b _ h
    rw [phase_swap (by decide : (0 : Fin 3) ≠ 1), neg_one_mul] at he
    exact he
  · intro i j k
    have h : three H ((i,j),(k,())) = three H ((i,k),(j,())) ∘ Equiv.swap 1 2 := by
      funext a
      fin_cases a <;> rfl
    have he := embed_perm (three H) b _ h
    rw [phase_swap (by decide : (1 : Fin 3) ≠ 2), neg_one_mul] at he
    exact he

variable [Fintype H] [DecidableEq H]

lemma sound (α : State (Three H)) (β : State (Two H)) : score (test H) α β ≤ 2 / 3 :=
  product_bound _ _ (isometry _) (isometry _) α β
    (marginal_bound _ _ alternating_three α)

lemma properties (H : Type) [Fintype H] [DecidableEq H] :
    (test H).PosSemidef ∧ (1 - test H).PosSemidef ∧ SepPositive (test H) :=
  ⟨effect_psd _ _, effect_complement _ _ (isometry _) (isometry _), effect_separable _ _⟩

end Asym
end LogRank.PPT.Wedge
