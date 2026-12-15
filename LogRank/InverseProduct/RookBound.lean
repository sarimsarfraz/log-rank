module
public import LogRank.InverseProduct.Main
public import LogRank.InverseProduct.Rook
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! The full symmetric inverse monoid has the two-thirds bound without an external classification input. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct.Rook
open Finset
open scoped Classical Pointwise


variable {X : Type}

theorem permutation_factors (X : Type) [Fintype X] :
    OnFactors (Equiv.Perm X) AlternatingFactor := by
  rcases le_or_gt (Nat.card X) 4 with h|h
  · let _ := Equiv.Perm.isSolvable h
    exact OnFactors.of_solvable
  let _ := alternatingGroup.isSimpleGroup (α := X) (by omega)
  refine OnFactors.normal (alternatingGroup X) ?_ ?_
  · refine OnFactors.of_simple ?_
    intro G _ p
    exact ⟨Fintype.card X,⟨p.symm.trans (Fintype.equivFin X).altCongrHom⟩⟩
  let _ : IsMulCommutative (Equiv.Perm X ⧸ alternatingGroup X) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr alternatingGroup.commutator_perm_le
  exact OnFactors.of_solvable

theorem max_factors [Fintype X] (e : Idem (Rook X)) :
    OnFactors (MaxGroup e) AlternatingFactor :=
  (permutation_factors _).of_surjective (symmetric e).symm.toMonoidHom
    (symmetric e).symm.surjective

end LogRank.InverseProduct.Rook

namespace LogRank

theorem rook_two_thirds : InverseProduct.Rook.Bound := by
  intro X _ f
  apply inverse_concrete _ _ f
  intro e
  refine (InverseProduct.Rook.max_factors e).mono ?_
  intro G _ _ _ _ h
  exact Or.inl (Or.inl (Or.inl h))

end LogRank
