module
public import LogRank.ClassicalDegreeSpec
public import LogRank.ClassicalDegree.Basis
public import LogRank.ClassicalDegree.RankOne

/-!
# Standard special unitary groups over finite fields

This connects the explicit coordinate model to Mathlib's group and
transports the results through commutators and all central quotients.
-/

@[expose] public section
noncomputable section
namespace LogRank
open Real Subgroup Matrix
open scoped Classical Matrix

variable {G H S : Type} [Group G] [Group H] [Group S]

lemma CentralImage.pull (h : CentralImage H S) (e : G ≃* H) : CentralImage G S := by
  obtain ⟨p,hp,hk⟩ := h
  refine ⟨p.comp e.toMonoidHom,hp.comp e.surjective,?_⟩
  intro x hx
  have hc : e x ∈ center H := hk (show e x ∈ p.ker from hx)
  rw [mem_center_iff]
  intro y
  apply e.injective
  rw [map_mul,map_mul,mem_center_iff.mp hc]

namespace ClassicalDegree

def derivedEquiv (e : G ≃* H) :
    _root_.commutator G ≃* _root_.commutator H :=
  (e.subgroupMap _).trans (MulEquiv.subgroupCongr
    (map_commutator_of_surjective (f := e.toMonoidHom) e.surjective))

lemma QuotientOrder.transport {C : ℝ} (h : QuotientOrder G C) (e : G ≃* H) :
    QuotientOrder H C := by
  intro S ι _ _ _ _ p hp hk ρ hi hu
  obtain ⟨f,hf,hk'⟩ := CentralImage.pull (S := S) ⟨p,hp,hk⟩ e
  exact h S ι f hf hk' ρ hi hu

variable {F m : Type} [Field F] [StarRing F] [Finite F] [Fintype m] [DecidableEq m]

/-- Mathlib's standard SU group has a hyperbolic model with at most one tail coordinate. -/
theorem standard_model (m : Type) [Fintype m] [DecidableEq m] (hn : starRingEnd F ≠ RingHom.id F) :
    ∃ (n t : ℕ) (c : F), 2*n+t = Fintype.card m ∧ t ≤ 1 ∧
      Nonempty (unitary (Fin n) (starRingEnd F) c (pair (n := Fin t) (starRingEnd F)) ≃*
        specialUnitaryGroup m F) := by
  let n := Fintype.card m / 2
  let t := Fintype.card m % 2
  have hm : 2*n+t = Fintype.card m := by unfold n t; omega
  have ht : t ≤ 1 := by unfold t; omega
  obtain ⟨c,⟨e⟩⟩ := hyperbolic (n := Fin n) (t := Fin t) hn
  let f : Index (Fin n) (Fin t) ≃ m := Fintype.equivOfCardEq (by
    simp only [Index,Fintype.card_sum,Fintype.card_fin]
    omega)
  exact ⟨n,t,c,hm,ht,⟨e.trans (standard_reindex f)⟩⟩

omit [Finite F] in
lemma standard_subsingleton (hm : Fintype.card m ≤ 1) :
    Subsingleton (specialUnitaryGroup m F) := by
  let _ := Fintype.card_le_one_iff_subsingleton.mp hm
  let f : specialUnitaryGroup m F → SpecialLinearGroup m F :=
    fun A => ⟨A.val,(mem_specialUnitaryGroup_iff.mp A.property).2⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun A : SpecialLinearGroup m F => A.val) h)
  exact hi.subsingleton

theorem standard_order (m : Type) [Fintype m] [DecidableEq m] (hn : starRingEnd F ≠ RingHom.id F) :
    QuotientOrder (specialUnitaryGroup m F) 162 ∧
    QuotientOrder (_root_.commutator (specialUnitaryGroup m F)) 162 := by
  by_cases h : Fintype.card m ≤ 1
  · let _ := standard_subsingleton (F := F) h
    exact ⟨tiny (by simp),tiny (by simp)⟩
  obtain ⟨n,t,c,hm,ht,⟨e⟩⟩ := standard_model m hn
  have hall : QuotientOrder (unitary (Fin n) (starRingEnd F) c (pair (n := Fin t) (starRingEnd F))) 162 ∧
      QuotientOrder (_root_.commutator
        (unitary (Fin n) (starRingEnd F) c (pair (n := Fin t) (starRingEnd F)))) 162 := by
    by_cases h1 : n=1
    · subst n
      exact unitary_one_order (σ := starRingEnd F) star_star hn (by rw [Fintype.card_fin]; omega) c _
    exact unitary_order (by rw [Fintype.card_fin]; omega)
      (by rw [Fintype.card_fin,Fintype.card_fin]; omega) _ _ _
  exact ⟨hall.1.transport e,hall.2.transport (derivedEquiv e)⟩

end ClassicalDegree

variable {F m : Type} [Field F] [StarRing F] [Finite F] [Fintype m] [DecidableEq m]

theorem UnitaryFactor.of_standard (hn : starRingEnd F ≠ RingHom.id F) (hm : 2 ≤ Fintype.card m)
    (h : CentralImage (specialUnitaryGroup m F) S ∨
      CentralImage (_root_.commutator (specialUnitaryGroup m F)) S) : UnitaryFactor S := by
  obtain ⟨n,t,c,hc,ht,⟨e⟩⟩ := ClassicalDegree.standard_model m hn
  refine ⟨F,inferInstance,inferInstance,n,t,starRingEnd F,c,ClassicalDegree.pair (starRingEnd F),star_star,hn,
    by omega,by omega,?_⟩
  exact h.imp (fun a => a.pull e) (fun a => a.pull (ClassicalDegree.derivedEquiv e))

theorem ClassicalFactor.of_standard (hn : starRingEnd F ≠ RingHom.id F)
    (h : CentralImage (specialUnitaryGroup m F) S ∨
      CentralImage (_root_.commutator (specialUnitaryGroup m F)) S) : ClassicalFactor S := by
  by_cases hm : 2 ≤ Fintype.card m
  · exact Or.inr (Or.inr (UnitaryFactor.of_standard hn hm h))
  let _ := ClassicalDegree.standard_subsingleton (F := F) (m := m) (by omega)
  have hs : Subsingleton S := by
    rcases h with ⟨p,hp,_⟩|⟨p,hp,_⟩
    · exact hp.subsingleton
    exact hp.subsingleton
  exact Or.inl (Or.inr (Or.inr (Or.inr (by simp))))

end LogRank
