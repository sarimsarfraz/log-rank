module
public import LogRank.GroupClosure.Domain

/-!
# Essential coordinates

A label is essential in a coordinate if no function omitting that coordinate
can reproduce it even after restricting to a positive subevent. To extract a
description, minimize over the finite set of possible coordinate sets. The
product agreement estimate makes every remaining coordinate essential.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Filter Finset

namespace LogRank.GroupClosure
open Parent Fusion

private theorem agreement_theorem (A I : Type) [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
    (p : A → ℝ) (E : (I → A) → Prop) (g h : (I → A) → A) (J K : Finset I)
    (hp : IsLaw p) (hg : Uses J g) (hh : Uses K h) (he : ∀ x, E x → g x = h x) :
    ∃ r, Uses (J ∩ K) r ∧ (mass p E)^2 ≤ mass p (fun x => E x ∧ g x = r x) := by
  let event := fun (y x : I → A) ↦ E x ∧ E (blend K x y)
  obtain ⟨y, _, hy⟩ := univ.exists_max_image (fun y ↦ mass p (event y)) univ_nonempty
  refine ⟨fun x ↦ g (blend K x y), Agreement.uses_inter hg K y, ?_⟩
  have hq : IsLaw (iid (I := I) p) := law_iid hp
  calc
    _ ≤ avg (iid p) (fun z ↦ mass p (event z)) := Agreement.resample hp E K
    _ ≤ avg (iid (I := I) p) (fun _ ↦ mass p (event y)) :=
      avg_mono hq (fun z ↦ hy z (mem_univ z))
    _ = mass p (event y) := avg_const hq _
    _ ≤ _ := by
      rw [mass_avg, mass_avg]
      apply avg_mono hq
      intro x
      apply mark_mono
      intro hx
      exact ⟨hx.1, (he x hx.1).trans
        ((blend_preserves_left hh x y).symm.trans (he _ hx.2).symm)⟩

theorem identity_theorem {A M : Type} [Fintype A] [AddCommMonoid M] (key : A → M)
    (p : A → ℝ) (hp : IsLaw p) :
    KeyCert key p (fun _ : Unit → A => True) (fun x => x ()) 0 1 := by
  refine ⟨Sum.inl (), fun _ _ ↦ True, fun x u ↦ Sum.elim x u,
    fun x u _ ↦ ⟨trivial, rfl, by rw [Fintype.sum_sum_type]; rfl⟩, ?_, ?_⟩
  · intro x _
    simpa using (law_iid (I := Fin 0) hp).2.symm.le
  · apply (cap_iff _ _ _ _).mp
    intro F _
    rw [avg_join p F]
    simp


variable {X : Model} {I : Type} [Fintype I] [DecidableEq I]
variable {E F H : Event X I} {g h : Label X I} {J K : Finset I}

/-- Two descriptions agree on the intersection of their input sets after
a further restriction of positive mass. -/
lemma intersect (he : Large E) (hg : OnCoords g J) (hh : OnCoords h K)
    (heq : Agrees E g h) :
    ∃ (F : Event X I) (r : Label X I),
      Large F ∧ Refines F E ∧ OnCoords r (J ∩ K) ∧ Agrees F g r := by
  obtain ⟨c,hc,_,hE⟩ := he
  have ht : ∀ᶠ i in U, ∃ r : Input X I i → X.A i, Uses (J ∩ K) r ∧
      c^2 ≤ mass (X.p i) (fun x => E i x ∧ g i x = r x) := by
    filter_upwards [hE,hg,hh,heq] with i hE hg hh heq
    obtain ⟨r, hr, ht⟩ := agreement_theorem _ _ _ _ _ _ _ _ (X.atIndex i).law hg hh heq
    exact ⟨r, hr, (pow_le_pow_left₀ hc.le hE 2).trans ht⟩
  obtain ⟨r, hr⟩ := late_choice ht
  refine ⟨fun i x => E i x ∧ g i x = r i x, r, ?_, ?_, ?_, ?_⟩
  · exact large_of_bound (sq_pos_of_pos hc) (hr.mono fun _ hi => hi.2)
  · exact Eventually.of_forall fun _ _ hx => hx.1
  · exact hr.mono fun _ hi => hi.1
  · exact Eventually.of_forall fun _ _ hx => hx.2

def Essential (E : Event X I) (g : Label X I) (j : I) : Prop :=
  ∀ (F : Event X I) (h : Label X I),
    Large F → Refines F E → OnCoords h (univ.erase j) → Agrees F g h → False

lemma Essential.shrink {j : I} (h : Essential E g j) (hf : Refines F E) :
    Essential F g j := fun H z hH hsub => h H z hH (hsub.trans hf)

def Described (E : Event X I) (g : Label X I) (J : Finset I) : Prop :=
  ∃ (F : Event X I) (h : Label X I), Large F ∧ Refines F E ∧ OnCoords h J ∧ Agrees F g h

lemma minimal (he : Large E) (g : Label X I) :
    ∃ (F : Event X I) (r : Label X I) (J : Finset I),
      Large F ∧ Refines F E ∧ OnCoords r J ∧ Agrees F g r ∧ ∀ j ∈ J, Essential F r j := by
  let T := univ.filter (Described E g)
  have ht : (univ : Finset I) ∈ T :=
    mem_filter.mpr ⟨mem_univ _, E, g, he, .refl E, .univ g, .refl _ _⟩
  obtain ⟨J, hJ, hmin⟩ := T.exists_min_image card ⟨_, ht⟩
  obtain ⟨F, r, hF, hf, hr, heq⟩ := (mem_filter.mp hJ).2
  refine ⟨F, r, J, hF, hf, hr, heq, ?_⟩
  intro j hj H h hH hsub hh hagree
  obtain ⟨S, t, hS, hs, ht, he'⟩ := intersect hH hr hh hagree
  have hm : J ∩ univ.erase j ∈ T :=
    mem_filter.mpr ⟨mem_univ _, S, t, hS, hs.trans (hsub.trans hf), ht,
      (heq.shrink (hs.trans hsub)).trans he'⟩
  have hlt : J ∩ univ.erase j ⊂ J := by
    refine ⟨inter_subset_left, ?_⟩
    intro h
    exact (mem_erase.mp (mem_inter.mp (h hj)).2).1 rfl
  exact (card_lt_card hlt).not_ge (hmin _ hm)

end LogRank.GroupClosure
