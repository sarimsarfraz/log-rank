module
public import LogRank.Sections.Basic

/-! The section bound is preserved by arbitrary extensions. -/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

namespace Small

lemma extension (f : G →* H) (hk : Small f.ker B) (hh : Small H B) :
    Small G B := by
  intro U S _ _ hn p hp
  let π := f.subgroupMap U
  have hu : Function.Surjective π := f.subgroupMap_surjective U
  have hnorm : (π.ker.map p).Normal := (inferInstance : π.ker.Normal).map p hp
  rcases hnorm.eq_bot_or_eq_top with he|he
  · let k : {g : U →* S // π.ker ≤ g.ker} := ⟨p,(Subgroup.map_eq_bot_iff _).mp he⟩
    let e := MonoidHom.liftOfSurjective (G₃ := S) π hu
    have hr : (e k).comp π = p := congrArg Subtype.val (e.symm_apply_apply k)
    refine hh (U.map f) S hn (e k) ?_
    rw [← hr] at hp
    exact Function.Surjective.of_comp hp
  · let i : π.ker →* f.ker :=
      (U.subtype.comp π.ker.subtype).codRestrict f.ker (fun x =>
        MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp x.property)))
    have hi : Function.Injective i := fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun x : f.ker => x.val) e))
    refine (hk.of_injective i hi) ⊤ S hn (p.comp (π.ker.subtype.comp (⊤ : Subgroup π.ker).subtype)) ?_
    intro s
    obtain ⟨u,hu,he⟩ := show s ∈ π.ker.map p from he.symm ▸ mem_top s
    exact ⟨⟨⟨u,hu⟩,mem_top _⟩,he⟩

lemma normal (N : Subgroup G) [N.Normal] (hn : Small N B) (hq : Small (G ⧸ N) B) :
    Small G B := by
  apply extension (QuotientGroup.mk' N) _ hq
  rwa [QuotientGroup.ker_mk']

end Small

end LogRank.Sections
