module

public import LogRank.LocalProfile.Spec

/-!
# Inheritance of the degree condition and extension closure
-/

@[expose] public section
noncomputable section
namespace LogRank.LocalProfile
open GroupEntropy Interaction.Clifford LinearNormalizer Finset Subgroup
open Chief Sections MulAction
open scoped Classical Matrix commutatorElement Pointwise

namespace Condition

variable {G H : Type} [Group G] [Group H] {r r' : ℕ} {B C : ℝ}

lemma of_profile (h : Profile G B) : Condition G r B :=
  fun U hu P _ _ hn p hp _ _ _ _ _ _ _ => h U hu P hn p hp

lemma mono (h : Condition G r B) (hr : r' ≤ r) (hb : B ≤ C) : Condition G r' C := by
  intro U hu P _ _ hn p hp δ _ _ _ V hv hd
  exact (h U hu P hn p hp δ V hv (hd.trans (Nat.pow_le_pow_left hr _))).imp_left
    (fun s => s.mono hb)

lemma of_surjective (h : Condition G r B) (f : G →* H) (hf : Function.Surjective f) :
    Condition H r B := by
  intro U hu P _ _ hn p hp
  exact h (U.comap f) (hu.comap f) P hn (p.comp (f.subgroupComap U))
    (hp.comp (f.subgroupComap_surjective U hf))

lemma subnormal (h : Condition G r B) {U : Subgroup G} (hu : U.IsSubnormal) :
    Condition U r B := by
  intro V hv P _ _ hn p hp
  let e := V.equivMapOfInjective U.subtype U.subtype_injective
  exact h _ (hv.trans' hu) P hn (p.comp e.symm.toMonoidHom) (hp.comp e.symm.surjective)

lemma extension (f : G →* H) (hf : Function.Surjective f) (hk : Condition f.ker r B)
    (hh : Condition H r B) : Condition G r B := by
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

lemma normal (N : Subgroup G) [N.Normal] (hn : Condition N r B)
    (hq : Condition (G ⧸ N) r B) : Condition G r B := by
  apply extension (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) _ hq
  rwa [QuotientGroup.ker_mk']

lemma simple [IsSimpleGroup G]
    (h : ∀ (δ : Type) [Fintype δ] [DecidableEq δ] [Nonempty δ] (U : URep G δ),
      Function.Injective U.mat → Fintype.card δ ≤ r^2 →
      Small G B ∨ ∃ k : ℕ, 7 ≤ k ∧ Nonempty (G ≃* alternatingGroup (Fin k))) :
    Condition G r B := by
  intro U hu P _ _ _ p hp δ _ _ _ V hv hd
  have ht := (hu.eq_bot_or_top_of_isSimpleGroup inferInstance).resolve_left
    (U.nontrivial_iff_ne_bot.mp hp.nontrivial)
  subst U
  let q := p.comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom
  have hq : Function.Surjective q := hp.comp Subgroup.topEquiv.symm.surjective
  have hi := (MonoidHom.ker_eq_bot_iff _).mp
    (q.normal_ker.eq_bot_or_eq_top.resolve_right (Subdirect.ker_ne_top hq))
  let W : URep G δ :=
    { mat := V.mat.comp q
      inv g := (congrArg V.mat (map_inv q g)).trans (V.inv _) }
  rcases h δ W (hv.comp hi) hd with hs|⟨k,hk,⟨e⟩⟩
  · exact Or.inl (hs.of_surjective _ hq)
  exact Or.inr ⟨k,hk,⟨(MulEquiv.ofBijective q ⟨hi,hq⟩).symm.trans e⟩⟩

end Condition

end LogRank.LocalProfile
