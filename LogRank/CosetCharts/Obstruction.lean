module

public import LogRank.RelativeNormalizer.Index

/-!
# Detecting a failure of the composition profile
-/

@[expose] public section
noncomputable section
namespace LogRank.CosetCharts
open Subgroup Chief MulAction Real
open scoped Classical

variable {G Q X : Type} [Group G] [Group Q] {B : ℝ}

/-- An inclusion-minimal subnormal obstruction to a profile is invisible in
every profile-bounded image of every intermediate subgroup. -/
theorem obstruction [Finite G] (h : ¬ Profile G B) :
    ∃ U : Subgroup G, ¬ Profile U B ∧
      ∀ K : Subgroup G, ∀ hUK : U ≤ K, ∀ (Q : Type) [Group Q] (p : K →* Q),
        Function.Surjective p → Profile Q B → ∀ u : U, p (inclusion hUK u) = 1 := by
  let S : Set (Subgroup G) := {V | V.IsSubnormal ∧ ¬ Profile V B}
  have ht : ¬ Profile (⊤ : Subgroup G) B := fun he =>
    h (he.of_equiv (Subgroup.topEquiv (G := G)))
  obtain ⟨U,⟨hu,hb⟩,hmin⟩ := (Set.toFinite S).exists_minimal ⟨⊤,IsSubnormal.top,ht⟩
  refine ⟨U,hb,?_⟩
  intro K hUK Q _ p hp hq u
  let V := U.subgroupOf K
  let e : U ≃* V := (subgroupOfEquivOfLe hUK).symm
  let q := (p.subgroupMap V).comp e.toMonoidHom
  have hs : Function.Surjective q := (p.subgroupMap_surjective V).comp e.surjective
  have hv : Profile (V.map p) B := hq.subnormal (hu.subgroupOf.map hp)
  let W := q.ker.map U.subtype
  have hw : W.IsSubnormal := q.normal_ker.isSubnormal.trans' hu
  have hn : ¬ Profile W B := by
    intro hW
    let j := q.ker.equivMapOfInjective U.subtype U.subtype_injective
    exact hb (Profile.extension q hs (hW.of_equiv j.symm) hv)
  have hle : U ≤ W := hmin ⟨hw,hn⟩ (map_subtype_le _)
  obtain ⟨v,hv',he⟩ := hle u.property
  have he' : v = u := Subtype.ext he
  subst v
  exact congrArg Subtype.val (MonoidHom.mem_ker.mp hv')

end LogRank.CosetCharts
