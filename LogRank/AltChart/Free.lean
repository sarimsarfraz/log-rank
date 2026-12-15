module
public import LogRank.AltChart.Product

/-! The exact map from the perfect preimage onto the unmarked permutations. -/
@[expose] public section
noncomputable section
namespace LogRank.AltChart
open AltProjective Chief Coordinate Finset Subgroup Equiv
open scoped Classical Pointwise commutatorElement

variable {I α T G H : Type} [Fintype α] [DecidableEq α] [Group T] [Group G] [Group H]

abbrev Free (S : Marks I α) := ∀ i, alternatingGroup ↥((S i)ᶜ)

def includeFree (S : Marks I α) : Free S →* Alt I α where
  toFun g i := alternatingGroup.ofSubtype ((S i)ᶜ) (g i)
  map_one' := funext fun i => map_one (alternatingGroup.ofSubtype ((S i)ᶜ))
  map_mul' x y := funext fun i => map_mul (alternatingGroup.ofSubtype ((S i)ᶜ)) (x i) (y i)

lemma include_inj (S : Marks I α) : Function.Injective (includeFree S) :=
  fun _ _ h => funext fun i => alternatingGroup.ofSubtype_injective (congrFun h i)

lemma range_free (S : Marks I α) : (includeFree S).range = fixed S := by
  ext g
  constructor
  · rintro ⟨v,rfl⟩ i _
    exact ⟨v i,rfl⟩
  intro hg
  have h i : ∃ x, alternatingGroup.ofSubtype (S i)ᶜ x = g i := hg i (Set.mem_univ i)
  choose v hv using h
  exact ⟨v,funext hv⟩

def freeEquiv (S : Marks I α) : Free S ≃* fixed S :=
  MulEquiv.ofBijective ((includeFree S).codRestrict (fixed S)
    (fun x => by rw [← range_free]; exact ⟨x,rfl⟩))
    ⟨fun _ _ h => include_inj S (congrArg Subtype.val h), by
      rintro ⟨g,hg⟩
      rw [← range_free] at hg
      obtain ⟨x,rfl⟩ := hg
      exact ⟨x,rfl⟩⟩

variable (p : T →* Alt I α) (S : Marks I α)

def project : away p S →* Free S :=
  (freeEquiv S).symm.toMonoidHom.comp
    ((p.comp (away p S).subtype).codRestrict (fixed S) fun x => away_fixed (p := p) x.property)

lemma include_project (s : away p S) : includeFree S (project p S s) = p s :=
  congrArg Subtype.val ((freeEquiv S).apply_symm_apply ⟨p s,away_fixed s.property⟩)

lemma project_ker (s : away p S) : project p S s = 1 ↔ p s = 1 := by
  rw [← (include_inj S).eq_iff,include_project,map_one]

lemma point_image (s : away p S) (i : I) (x : ↥((S i)ᶜ)) :
    (((project p S s i : Perm ↥((S i)ᶜ)) x) : α) = (p s i:Perm α) x := by
  rw [← include_project]
  change _ = ((alternatingGroup.ofSubtype (S i)ᶜ (project p S s i)):Perm α) x.val
  rw [alternatingGroup.coe_ofSubtype,Perm.ofSubtype_apply_coe]

variable [Fintype I]

theorem fixed_perfect (hs : ∀ i, 5 ≤ (S i)ᶜ.card) : ⁅fixed S,fixed S⁆ = fixed S := by
  apply le_antisymm (commutator_le_of_le le_rfl le_rfl)
  have he : ∀ i, ((AA (S i)ᶜ).map (coord i)) ≤ fixed S :=
    Subgroup.pi_le_iff.mp (le_refl (fixed S))
  apply Subgroup.pi_le_iff.mpr
  intro i
  exact le_trans (le_of_eq (show _ = ⁅(AA (S i)ᶜ).map (coord i),(AA (S i)ᶜ).map (coord i)⁆
    by rw [← map_commutator,AA_perfect (hs i)]; rfl)) (commutator_mono (he i) (he i))

variable [Finite T]

theorem project_surjective (hp : Function.Surjective p) (hs : ∀ i, 5 ≤ (S i)ᶜ.card) :
    Function.Surjective (project p S) := by
  intro g
  have he : (away p S).map p = fixed S := by
    rw [away,residual_map,map_comap_eq_self_of_surjective hp,residual_eq (fixed_perfect S hs)]
  have hm : includeFree S g ∈ (away p S).map p := by rw [he,← range_free]; exact ⟨g,rfl⟩
  obtain ⟨t,ht,he'⟩ := hm
  exact ⟨⟨t,ht⟩,include_inj S ((include_project p S _).trans he')⟩

end LogRank.AltChart
