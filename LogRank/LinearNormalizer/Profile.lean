module
public import LogRank.LinearNormalizer.Normal
public import LogRank.Chief.Profile

/-! Passing a simple-group size dichotomy through the primitive core. -/
@[expose] public section
noncomputable section
namespace LogRank.LinearNormalizer
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical commutatorElement Matrix ComplexConjugate

variable {D δ : Type} [Group D] [Fintype D] [Fintype δ] [DecidableEq δ] [Nonempty δ]
    {U : URep D δ} {r : ℕ} {B : ℝ}


open Sections Chief

lemma simple_profile {G : Type} [Group G] [IsSimpleGroup G]
    (hd : Small G B ∨ ∃ k : ℕ, 7 ≤ k ∧ Nonempty (G ≃* alternatingGroup (Fin k))) :
    Profile G B := by
  rcases hd with hh|⟨k,hk,⟨e⟩⟩
  · exact Profile.of_small hh
  intro H hH P _ _ _ p hp
  right
  obtain ⟨x,hx⟩ := exists_ne (1:P)
  obtain ⟨y,hy⟩ := hp x
  have hh : p y ≠ 1 := hy.symm ▸ hx
  have hn := hH.normal_of_isSimpleGroup inferInstance
  rcases hn.eq_bot_or_eq_top with h|h
  · have he : y = 1 := Subtype.ext (mem_bot.mp (h ▸ y.property))
    exact (hh (by rw [he,map_one])).elim
  subst H
  let f := p.comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom
  have hs : Function.Surjective f := hp.comp Subgroup.topEquiv.symm.surjective
  have hi : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff]
    refine (Subgroup.Normal.eq_bot_or_eq_top _).resolve_right fun he => ?_
    obtain ⟨z,hz⟩ := hs x
    exact hx (hz.symm.trans (MonoidHom.mem_ker.mp (he.symm ▸ mem_top z)))
  exact ⟨k,hk,⟨(MulEquiv.ofBijective f ⟨hi,hs⟩).symm.trans e⟩⟩

lemma profile_prod {G H : Type} [Group G] [Group H] (hg : Profile G B)
    (hh : Profile H B) : Profile (G × H) B := by
  let p := MonoidHom.fst G H
  let f : H →* p.ker := (MonoidHom.inr G H).codRestrict _ (fun _ => MonoidHom.mem_ker.mpr rfl)
  refine Profile.extension p (fun g => ⟨(g,1),rfl⟩) (hh.of_surjective f ?_) hg
  intro y
  exact ⟨y.val.2,Subtype.ext (Prod.ext (MonoidHom.mem_ker.mp y.property).symm rfl)⟩

omit [Fintype D] in
lemma profile_sup {C L : Subgroup D} (hc : C ≤ centralizer L)
    (hC : Profile C B) (hL : Profile L B) : Profile (C ⊔ L : Subgroup D) B := by
  rw [← product_range hc]
  exact (profile_prod hC hL).of_surjective _ (productHom hc).rangeRestrict_surjective

omit [Fintype D] in
lemma profile_join {s : Finset (Subgroup D)} (hc : Commutes s)
    (hp : ∀ L ∈ s, Profile L B) : Profile (Joined s) B := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show Joined (∅ : Finset (Subgroup D)) = ⊥ by simp [Sections.Joined]]
    exact Profile.of_small Small.solvable
  | @insert L s hl ih =>
    have hs := subset_insert L s
    rw [show Joined (insert L s) = L ⊔ Joined s by simp [Sections.Joined]]
    exact profile_sup (le_centralizer_iff.mp (hc.outside hs (mem_insert_self _ _) hl))
      (hp _ (mem_insert_self _ _)) (ih (hc.subset hs) (fun K hk => hp K (hs hk)))

theorem core_profile {C : Subgroup D} {s : Finset (Subgroup D)}
    (hd : Dichotomy r B) (hu : Function.Injective U.mat) (hr : Fintype.card δ ≤ r)
    (hp : Primitive U) (hc : Core C s) : Profile (C ⊔ Joined s : Subgroup D) B := by
  let _ := classTwo_solvable hc.classTwo
  refine profile_sup (le_centralizer_iff.mp hc.central) (Profile.of_small Small.solvable)
    (profile_join hc.commute fun L hl => ?_)
  let _ := (hc.components L hl).simple
  exact Profile.normal (center L) (Profile.of_small Small.solvable)
    (simple_profile (component_dichotomy hd hu hr hp hc hl))

end LogRank.LinearNormalizer
