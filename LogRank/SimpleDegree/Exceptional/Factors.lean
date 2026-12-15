module
public import LogRank.SimpleDegree.Exceptional.FactorSpec
public import LogRank.SimpleDegree.Exceptional.E8
public import LogRank.SimpleDegree.Exceptional.LargeRee
public import LogRank.SimpleDegree.Exceptional.OctonionFactors
public import LogRank.SimpleDegree.TwistedSeparation
public import LogRank.SimpleDegree.TwistedDifferences
public import LogRank.Difference.Degree

/-! Two independent structural certificates for each exceptional matrix family. -/
@[expose] public section
noncomputable section
namespace LogRank

open Exceptional SimpleDegree

variable {S : Type} [Group S]

theorem E8Factor.certificates (h : E8Factor S) : ManySeparated S ∧ FewDifferences S := by
  obtain ⟨F,_,_,p,hp,hk⟩ := h
  exact e8_central_criteria p hp hk

theorem LargeReeFactor.certificates (h : LargeReeFactor S) : ManySeparated S ∧ FewDifferences S := by
  obtain ⟨F,_,_,_,m,hq,p,hp,hk⟩ := h
  exact large_ree_central_criteria hq p hp hk

private lemma nontrivial_of_differences (h : FewDifferences S) : Nontrivial S := by
  obtain ⟨_,_,_,⟨t,ht⟩,⟨h₁,_⟩,_⟩ := h
  exact ⟨t,1,fun he => h₁ (he ▸ ht)⟩

theorem ExceptionalFactor.certificates (h : ExceptionalFactor S) :
    ManySeparated S ∧ FewDifferences S := by
  rcases h with h | h | h | h | h
  · exact h.certificates.2
  · exact h.certificates
  · obtain ⟨F,_,_,_,m,hq,p,hp,hk⟩ := h
    have hd := suzuki_central_differences m hq p hp hk
    let _ := nontrivial_of_differences hd
    exact ⟨suzuki_central_separation m hq p hp hk,hd⟩
  · obtain ⟨F,_,_,_,m,_,p,hp,hk⟩ := h
    have hd := small_ree_central_differences m p hp hk
    let _ := nontrivial_of_differences hd
    exact ⟨small_ree_central_separation m p hp hk,hd⟩
  exact h.certificates

theorem ExceptionalFactor.differences (h : ExceptionalFactor S) : FewDifferences S :=
  h.certificates.2

theorem ExceptionalFactor.separated (h : ExceptionalFactor S) : ManySeparated S :=
  h.certificates.1

theorem ExceptionalFactor.quadratic (h : ExceptionalFactor S) : QuadraticDegree S :=
  Difference.quadratic h.differences

theorem ExceptionalFactor.structural (h : ExceptionalFactor S) : StructuralFactor S :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.differences))))

theorem ConcreteFactor.structural (h : ConcreteFactor S) : StructuralFactor S :=
  h.elim Or.inl ExceptionalFactor.structural

theorem ConcreteClassification.structure_bound (h : ConcreteClassification) : SimpleStructure :=
  fun S _ _ _ hn => (h S hn).structural

end LogRank

