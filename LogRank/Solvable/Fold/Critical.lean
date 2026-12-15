module
public import LogRank.Interaction.Refine
public import LogRank.GroupEntropy.Equivalent
public import LogRank.UnitaryBasis.Characters

/-! Locate a first reducible restriction while keeping the original ambient group. -/
@[expose] public section
noncomputable section
namespace LogRank.GroupEntropy.URep
open Interaction Subgroup
open scoped Classical

variable {G ι : Type} [Group G] [Finite G] [Fintype ι] [DecidableEq ι]
  {U : URep G ι} {K : Subgroup G}

omit [Finite G] in
theorem scalar_map_subtype {H : Subgroup G} {L : Subgroup H} :
    (U.restrict (L.map H.subtype)).Scalar ↔ ((U.restrict H).restrict L).Scalar := by
  constructor
  · intro h M hM
    apply h
    rw [mem_inter_iff] at hM ⊢
    rintro ⟨_,x,hx,rfl⟩
    exact hM ⟨x,hx⟩
  intro h M hM
  apply h
  rw [mem_inter_iff] at hM ⊢
  intro x
  exact hM ⟨_,x,x.property,rfl⟩

theorem first_bad (hk : K.IsSubnormal) (hb : ¬ (U.restrict K).Scalar)
    (H : Subgroup G) (hle : K ≤ H) (hg : (U.restrict H).Scalar) :
    ∃ (T : Subgroup G) (L : Subgroup T), L.Normal ∧ K ≤ L.map T.subtype ∧
      (U.restrict T).Scalar ∧ ¬ ((U.restrict T).restrict L).Scalar := by
  induction he : K.relIndex H using Nat.strong_induction_on generalizing H with
  | ind n ih =>
    subst n
    have hn : K.subgroupOf H ≠ ⊤ := by
      intro ht
      exact hb ((le_antisymm hle (subgroupOf_eq_top.mp ht)) ▸ hg)
    obtain ⟨L,hL,hkL,_,_,hlt⟩ := subnormal_first hk.subgroupOf hn
    have hl : K ≤ L.map H.subtype := by
      intro x hx
      exact ⟨⟨x,hle hx⟩,hkL hx,rfl⟩
    by_cases h : (U.restrict (L.map H.subtype)).Scalar
    · have hi : K.relIndex (L.map H.subtype) < K.relIndex H :=
        (relIndex_comap K H.subtype L).symm.trans_lt hlt
      exact ih _ hi _ hl h rfl
    exact ⟨H,L,hL,hl,hg,fun hh => h (scalar_map_subtype.mpr hh)⟩

end LogRank.GroupEntropy.URep
