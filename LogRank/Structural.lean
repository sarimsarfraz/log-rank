module
public import LogRank.StructuralSpec
public import LogRank.Difference
public import LogRank.Separation.Protocol
public import LogRank.Separation.Linear
public import LogRank.Separation.FixedFree
public import LogRank.ClassicalDegree
public import LogRank.SimpleDegree.TwistedSeparation

/-! Uniform communication for mixtures of the verified families. -/
@[expose] public section
noncomputable section
namespace LogRank
open SimpleDegree Subgroup Matrix.SpecialLinearGroup
open scoped Classical MatrixGroups

variable {S : Type} [Group S]

theorem ContainsLinear.separated [Finite S] (h : ContainsLinear S) : ManySeparated S := by
  obtain ⟨F,_,_,n,hn,hs,p,hp⟩ := h
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; exact hn)
  obtain ⟨i,j,hij⟩ := exists_pair_ne (Fin n)
  refine Separation.special_linear p hij ?_ (by rw [Fintype.card_fin]; exact hs)
  intro he
  exact one_ne_zero ((transvection_mem_center_iff hij (1:F)).mp (hp he))

theorem SuzukiFactor.separated [Nontrivial S] (h : SuzukiFactor S) : ManySeparated S := by
  obtain ⟨F,_,_,_,m,hq,p,hp,hk⟩ := h
  exact suzuki_central_separation m hq p hp hk

theorem SmallReeFactor.separated [Nontrivial S] (h : SmallReeFactor S) : ManySeparated S := by
  obtain ⟨F,_,_,_,m,_,p,hp,hk⟩ := h
  exact small_ree_central_separation m p hp hk

theorem StructuralFactor.quadratic [Finite S] [Nontrivial S] (h : StructuralFactor S) :
    QuadraticOrAlt S := by
  rcases h with h|h|h|h|h|h
  · exact h.quadratic
  · exact Or.inr (Separation.quadratic h.separated)
  · exact Or.inr (Separation.quadratic h.separated)
  · exact Or.inr (Separation.quadratic h.separated)
  · exact Or.inr (Separation.quadratic h)
  exact Or.inr (Difference.quadratic h)

theorem structural_two_thirds : StructuralTwoThirds := by
  intro G _ _ h
  apply quadratic_factor_two_thirds G
  intro H hh S _ _ hn p hp
  have : Finite S := Finite.of_surjective p hp
  exact (h H hh S hn p hp).quadratic

theorem finite_group_of_structure (h : SimpleStructure) : FiniteGroupTwoThirds := by
  refine ⟨10^23,by norm_num,?_⟩
  intro G _ _ f
  apply structural_two_thirds G _ f
  intro H _ S _ _ hn p hp
  have : Finite S := Finite.of_surjective p hp
  exact h S hn

end LogRank
