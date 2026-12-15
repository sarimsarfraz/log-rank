module
public import LogRank.DegreeSpec
public import LogRank.Chief.Profile
public import LogRank.Products.Protocol

/-! Closure of a test on the nonabelian composition factors of a group. -/
@[expose] public section
noncomputable section
namespace LogRank.OnFactors
open Chief Subgroup
open scoped Classical

variable {G H : Type} [Group G] [Group H] {P Q : GroupProperty}

lemma mono [Finite G] (h : OnFactors G P)
    (hp : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S → P S → Q S) :
    OnFactors G Q := by
  intro U hu S _ _ hn p hf
  have : Finite S := Finite.of_surjective p hf
  exact hp S hn (h U hu S hn p hf)

lemma of_solvable [Group.IsSolvable G] : OnFactors G P := by
  intro U _ S _ _ hn p hp
  exact False.elim (hn ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr
    (Group.isSolvable_of_surjective hp)⟩⟩)

lemma of_simple [IsSimpleGroup G]
    (h : ∀ (S : Type) [Group S], (G ≃* S) → P S) : OnFactors G P := by
  intro U hu S _ _ _ p hp
  have ht := (hu.eq_bot_or_top_of_isSimpleGroup inferInstance).resolve_left
    (U.nontrivial_iff_ne_bot.mp hp.nontrivial)
  subst U
  let q := p.comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom
  have hq : Function.Surjective q := hp.comp Subgroup.topEquiv.symm.surjective
  have hi := (MonoidHom.ker_eq_bot_iff _).mp
    (q.normal_ker.eq_bot_or_eq_top.resolve_right (Subdirect.ker_ne_top hq))
  exact h S (MulEquiv.ofBijective q ⟨hi,hq⟩)

lemma of_surjective (h : OnFactors G P) (f : G →* H) (hf : Function.Surjective f) :
    OnFactors H P := by
  intro U hu S _ _ hn p hp
  exact h (U.comap f) (hu.comap f) S hn (p.comp (f.subgroupComap U))
    (hp.comp (f.subgroupComap_surjective U hf))

lemma subnormal (h : OnFactors G P) {U : Subgroup G} (hu : U.IsSubnormal) :
    OnFactors U P := by
  intro V hv S _ _ hn p hp
  let e := V.equivMapOfInjective U.subtype U.subtype_injective
  exact h _ (hv.trans' hu) S hn (p.comp e.symm.toMonoidHom) (hp.comp e.symm.surjective)

lemma extension (f : G →* H) (hf : Function.Surjective f) (hk : OnFactors f.ker P)
    (hh : OnFactors H P) : OnFactors G P := by
  intro U hu S _ _ hn p hp
  have hn' := (inferInstance : (f.comp U.subtype).ker.Normal).map p hp
  rcases hn'.eq_bot_or_eq_top with he|he
  · obtain ⟨q,hq⟩ := Subdirect.descend hp f he
    exact hh _ (hu.map hf) S hn q hq
  let V := U.subgroupOf f.ker
  let j : V →* U := (f.ker.subtype.comp V.subtype).codRestrict U (fun x => x.property)
  refine hk V hu.subgroupOf S hn (p.comp j) ?_
  intro a
  obtain ⟨u,hk',ha⟩ := show a ∈ (f.comp U.subtype).ker.map p from he.symm ▸ mem_top _
  exact ⟨⟨⟨u,hk'⟩,u.property⟩,ha⟩

lemma normal (N : Subgroup G) [N.Normal] (hn : OnFactors N P)
    (hq : OnFactors (G ⧸ N) P) : OnFactors G P := by
  apply extension (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) _ hq
  rwa [QuotientGroup.ker_mk']

lemma subdirect {I : Type} [Finite I] {T : I → Type} [∀ i, Group (T i)]
    (f : ∀ i, G →* T i) (hs : ∀ i, Function.Surjective (f i))
    (hi : ∀ x, (∀ i, f i x = 1) → x = 1) (hp : ∀ i, OnFactors (T i) P) :
    OnFactors G P := by
  intro U hu S _ _ hn p h
  obtain ⟨i,he⟩ := Subdirect.one_misses hn h (fun i => ((f i).comp U.subtype).ker)
    (fun _ => inferInstance) (fun x hx => Subtype.ext (hi x fun i => hx i))
  obtain ⟨q,hq⟩ := Subdirect.descend h (f i) he
  exact hp i _ (hu.map (hs i)) S hn q hq

lemma pi {I : Type} [Finite I] (T : I → Type) [∀ i, Group (T i)]
    (h : ∀ i, OnFactors (T i) P) : OnFactors (∀ i, T i) P := by
  refine subdirect (Pi.evalMonoidHom T) ?_ (fun x hx => funext hx) h
  intro i a
  refine ⟨Function.update (1 : ∀ j, T j) i a,?_⟩
  exact Function.update_self i a (1 : ∀ j, T j)

lemma prod (hg : OnFactors G P) (hh : OnFactors H P) : OnFactors (G × H) P := by
  let T : Bool → Type := fun i => cond i G H
  let _ : ∀ i, Group (T i) := fun i => by cases i <;> simp only [T,cond] <;> infer_instance
  let p : ∀ i, G × H →* T i
    | true => MonoidHom.fst _ _
    | false => MonoidHom.snd _ _
  refine subdirect p ?_ ?_ ?_
  · rintro (_|_) x
    · exact ⟨(1,x),rfl⟩
    · exact ⟨(x,1),rfl⟩
  · exact fun x hx => Prod.ext (hx true) (hx false)
  · rintro (_|_)
    · exact hh
    · exact hg

lemma closed (P : GroupProperty) :
    Products.ProductClosed (fun G _ => OnFactors G P) where
  pi _ T _ _ h := pi T h
  prod _ _ _ _ _ _ hg hh := prod hg hh

end LogRank.OnFactors
