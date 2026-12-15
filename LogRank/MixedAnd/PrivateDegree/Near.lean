module
public import LogRank.MixedAnd.PrivateDegree.Rank
public import LogRank.MixedAnd.Catalog

/-!
# Minimal changes suffice

At a point reached by a minimal change, each changed coordinate
individually witnesses sensitivity. Thus only short changes need to be
considered in a public test family.
-/

@[expose] public section
noncomputable section
namespace LogRank.PrivateDegree
open Finset
open scoped Classical

variable {I A : Type} [Fintype I] {T : I → Type} {f : (∀ i, T i) → Bool}
  {z u : ∀ i, T i} {b : ℕ} {S R : Finset I}

lemma change_nonempty (hne : f u ≠ f z) : (change z u).Nonempty := by
  by_contra! h
  apply hne
  congr 1
  funext i
  by_contra hn
  have hi : i ∈ change z u := mem_change.mpr (Ne.symm hn)
  simp [h] at hi

lemma Sensitive.nonempty (h : Sensitive f z S) : S.Nonempty := by
  obtain ⟨u,hs,hu⟩ := h
  exact (change_nonempty hu).mono hs

lemma BS.disjoint (hb : BS f b) (z : ∀ i, T i) {L : A → Finset I} {B : Finset A}
    (hs : Separated L B) (ha : ∀ a ∈ B, Sensitive f z (L a)) : B.card ≤ b := by
  have hi : Set.InjOn L B := by
    intro i hi j hj he
    by_contra hn
    obtain ⟨k,hk⟩ := (ha _ hi).nonempty
    exact disjoint_left.mp (hs _ hi _ hj hn) hk (he ▸ hk)
  rw [← card_image_of_injOn hi]
  refine hb z _ ⟨?_,?_⟩
  · intro s h t h' hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h'
    exact hs _ hi _ hj (fun he => hn (congrArg L he))
  intro s h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact ⟨subset_univ _,ha i hi⟩

variable [DecidableEq I] [∀ i, Fintype (T i)]

def near (z : ∀ i, T i) (R : Finset I) (b : ℕ) :=
  univ.filter fun u => (change z u).Nonempty ∧ change z u ⊆ R ∧ (change z u).card ≤ b

lemma near_spec (h : u ∈ near z R b) :
    (change z u).Nonempty ∧ change z u ⊆ R ∧ (change z u).card ≤ b :=
  (mem_filter.mp h).2

lemma minimal (hb : BS f b) (h : change z u ⊆ R) (hn : f u ≠ f z) :
    ∃ v ∈ near z R b, change z v ⊆ change z u ∧ f v ≠ f z := by
  let B := univ.filter fun v => change z v ⊆ change z u ∧ f v ≠ f z
  have hu : u ∈ B := mem_filter.mpr ⟨mem_univ _,Subset.rfl,hn⟩
  obtain ⟨v,hv,hm⟩ := exists_min_image B (fun v => (change z v).card) ⟨u,hu⟩
  obtain ⟨_,hle,hneq⟩ := mem_filter.mp hv
  refine ⟨v,mem_filter.mpr ⟨mem_univ _,change_nonempty hneq,hle.trans h,?_⟩,hle,hneq⟩
  refine hb.disjoint v (L := fun i => {i}) ?_ ?_
  · intro i hi j hj hn
    exact disjoint_left.mpr fun k hk hk' =>
      hn ((mem_singleton.mp hk).symm.trans (mem_singleton.mp hk'))
  intro i hi
  let t := Function.update v i (z i)
  have ht : change z t ⊆ change z v := by
    intro j hj
    by_cases he : j = i
    · subst j
      simp [t] at hj
    simpa [t,he] using hj
  refine ⟨t,?_,?_⟩
  · intro j hj
    by_cases he : j = i
    · exact mem_singleton.mpr he
    simp [t,he] at hj
  intro he
  have ht' : t ∈ B := mem_filter.mpr
    ⟨mem_univ _,ht.trans hle,fun h' => hneq (he.symm.trans h')⟩
  have heq := eq_of_subset_of_card_le ht (hm t ht')
  have : i ∈ change z t := heq.symm ▸ hi
  simp [t] at this

private def patches (z u : ∀ i, T i) : Finset (Σ i, T i) :=
  (change z u).image fun i => ⟨i,u i⟩

omit [∀ i, Fintype (T i)] in
private lemma recover (z u v : ∀ i, T i) (h : patches z u ⊆ patches z v)
    (i : I) (hi : z i ≠ u i) : u i = v i := by
  have hm : (⟨i,u i⟩ : Σ i, T i) ∈ patches z v :=
    h (mem_image.mpr ⟨i,mem_change.mpr hi,rfl⟩)
  obtain ⟨j,_,he⟩ := mem_image.mp hm
  have hji : j = i := congrArg Sigma.fst he
  subst j
  exact (eq_of_heq (Sigma.mk.inj he).2).symm

lemma card_near (z : ∀ i, T i) (R : Finset I) (b : ℕ) :
    (near z R b).card ≤ 2^explicitBits T b := by
  let E : Finset (Σ i, T i) := univ
  refine le_trans ?_ ((MixedAnd.card_words E b).trans ?_)
  · refine card_le_card_of_injOn (fun u => (patches z u).toList) ?_ ?_
    · intro u hu
      refine MixedAnd.mem_words (fun _ _ => mem_univ _) ?_
      rw [length_toList]
      exact card_image_le.trans (near_spec hu).2.2
    intro u _ v _ he
    have he' : patches z u = patches z v := by
      simpa using congrArg List.toFinset he
    funext i
    by_cases hu : z i = u i
    · by_cases hv : z i = v i
      · exact hu.symm.trans hv
      exact (recover z v u he'.symm.subset i hv).symm
    exact recover z u v he'.subset i hu
  unfold explicitBits
  rw [Nat.mul_comm b,pow_mul]
  unfold E
  rw [card_univ]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

end LogRank.PrivateDegree
