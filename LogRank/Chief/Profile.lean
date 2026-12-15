module
public import LogRank.Chief.Subdirect
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Bounding composition factors with an alternating exception

A nonabelian simple composition factor is represented as a simple
quotient of a subnormal subgroup. The profile below asks each such
factor to be small or alternating. This is preserved by extensions,
homomorphic images and subdirect products.
-/

@[expose] public section
noncomputable section
namespace LogRank.Chief
open Subgroup
open scoped Classical commutatorElement

variable {G Q : Type} [Group G] [Group Q]


variable {H : Type} [Group H] {B C : ℝ}

def Profile (G : Type) [Group G] (B : ℝ) : Prop :=
  ∀ U : Subgroup G, U.IsSubnormal → ∀ (P : Type) [Group P] [IsSimpleGroup P],
    ¬ IsMulCommutative P → ∀ p : U →* P, Function.Surjective p →
    Sections.Small P B ∨ ∃ k : ℕ, 7 ≤ k ∧ Nonempty (P ≃* alternatingGroup (Fin k))

namespace Subdirect

/-- A simple quotient killing the projection kernel factors through
the projected subgroup. -/
lemma descend {U : Subgroup G} {p : U →* Q} (hp : Function.Surjective p)
    (f : G →* H) (he : ((f.comp U.subtype).ker.map p) = ⊥) :
    ∃ q : U.map f →* Q, Function.Surjective q := by
  let π := f.subgroupMap U
  have hu : Function.Surjective π := f.subgroupMap_surjective U
  have hh : π.ker ≤ p.ker := by
    intro x hx
    exact (Subgroup.map_eq_bot_iff _).mp he
      (MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hx)))
  let k : {g : U →* Q // π.ker ≤ g.ker} := ⟨p,hh⟩
  let e := MonoidHom.liftOfSurjective (G₃ := Q) π hu
  have hr : (e k).comp π = p := congrArg Subtype.val (e.symm_apply_apply k)
  rw [← hr] at hp
  exact ⟨e k,Function.Surjective.of_comp hp⟩

/-- A perfect simple quotient cannot be covered by every member of a
finite family of normal subgroups of trivial intersection. -/
lemma one_misses [IsSimpleGroup Q] (hn : ¬ IsMulCommutative Q)
    {p : G →* Q} (hp : Function.Surjective p)
    {I : Type} [Finite I] (K : I → Subgroup G) (hK : ∀ i, (K i).Normal)
    (hi : ∀ x, (∀ i, x ∈ K i) → x = 1) :
    ∃ i, (K i).map p = ⊥ := by
  by_contra! h
  have ht : ∀ i, (K i).map p = ⊤ := fun i =>
    ((hK i).map p hp).eq_bot_or_eq_top.resolve_left (h i)
  have hh (s : Finset I) : (⨅ i ∈ s, K i).map p = ⊤ := by
    induction s using Finset.induction_on with
    | empty => simp [map_top_of_surjective p hp]
    | @insert i t _ ih =>
      have hn' : (⨅ j ∈ t, K j).Normal := normal_iInf_normal fun j => normal_iInf_normal fun _ => hK j
      have hm := Subgroup.map_mono (f := p)
        (commutator_le_inf (K i) (⨅ j ∈ t, K j))
      rw [map_commutator,ht i,ih,perfect hn] at hm
      simpa only [Finset.iInf_insert] using top_unique hm
  let _ := Fintype.ofFinite I
  have hb : (⨅ i ∈ Finset.univ, K i) ≤ p.ker := by
    intro x hx
    rw [hi x fun i => mem_iInf.mp (mem_iInf.mp hx i) (Finset.mem_univ i)]
    exact one_mem _
  exact bot_ne_top (((Subgroup.map_eq_bot_iff _).mpr hb).symm.trans (hh _))

end Subdirect

namespace Profile

lemma mono (h : Profile G B) (hc : B ≤ C) : Profile G C := by
  intro U hu P _ _ hn p hp
  exact (h U hu P hn p hp).imp_left (fun hh => hh.mono hc)

lemma of_small (h : Sections.Small G B) : Profile G B := by
  intro U _ P _ _ _ p hp
  exact Or.inl ((h.subgroup U).of_surjective p hp)

lemma of_surjective (h : Profile G B) (f : G →* H) (hf : Function.Surjective f) :
    Profile H B := by
  intro U hu P _ _ hn p hp
  exact h (U.comap f) (hu.comap f) P hn (p.comp (f.subgroupComap U))
    (hp.comp (f.subgroupComap_surjective U hf))

lemma subnormal (h : Profile G B) {U : Subgroup G} (hu : U.IsSubnormal) : Profile U B := by
  intro V hv P _ _ hn p hp
  let e := V.equivMapOfInjective U.subtype U.subtype_injective
  exact h _ (hv.trans' hu) P hn (p.comp e.symm.toMonoidHom) (hp.comp e.symm.surjective)

lemma extension (f : G →* H) (hf : Function.Surjective f) (hk : Profile f.ker B)
    (hh : Profile H B) : Profile G B := by
  intro U hu P _ _ hn p hp
  have hn' := (inferInstance : (f.comp U.subtype).ker.Normal).map p hp
  rcases hn'.eq_bot_or_eq_top with he|he
  · obtain ⟨q,hq⟩ := Subdirect.descend hp f he
    exact hh _ (hu.map hf) P hn q hq
  let V := U.subgroupOf f.ker
  let j : V →* U := (f.ker.subtype.comp V.subtype).codRestrict U (fun x => x.property)
  refine hk V hu.subgroupOf P hn (p.comp j) ?_
  intro a
  obtain ⟨u,hk',ha⟩ := show a ∈ (f.comp U.subtype).ker.map p from he.symm ▸ mem_top _
  exact ⟨⟨⟨u,hk'⟩,u.property⟩,ha⟩

lemma normal (N : Subgroup G) [N.Normal] (hn : Profile N B)
    (hq : Profile (G ⧸ N) B) : Profile G B := by
  apply extension (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) _ hq
  rwa [QuotientGroup.ker_mk']

lemma subdirect {I : Type} [Finite I] {Q : I → Type} [∀ i, Group (Q i)]
    (f : ∀ i, G →* Q i) (hs : ∀ i, Function.Surjective (f i))
    (hi : ∀ x, (∀ i, f i x = 1) → x = 1) (hp : ∀ i, Profile (Q i) B) :
    Profile G B := by
  intro U hu P _ _ hn p h
  obtain ⟨i,he⟩ := Subdirect.one_misses hn h (fun i => ((f i).comp U.subtype).ker)
    (fun _ => inferInstance) (fun x hx => Subtype.ext (hi x fun i => hx i))
  obtain ⟨q,hq⟩ := Subdirect.descend h (f i) he
  exact hp i _ (hu.map (hs i)) P hn q hq

end Profile
end LogRank.Chief
