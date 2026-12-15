module
public import LogRank.GroupClosure.Piece
public import LogRank.GroupClosure.Replicate

/-! Replicate a maximal description on independent rows. -/

@[expose] public section
noncomputable section
open scoped Classical
open Filter Finset
namespace LogRank.GroupClosure
variable {X : Model} {I : Type} [Fintype I] [DecidableEq I]
variable {E F : Event X I} {g h : Label X I} {J : Finset I}

private lemma mass_of_agreement (hf : Refines F E) (he : Agrees F g h) :
    ∀ᶠ i in U, mass (X.p i) (F i) ≤ mass (X.p i) (fun x => E i x ∧ g i x = h i x) := by
  filter_upwards [hf,he] with i hf he
  refine sum_le_sum fun x _ => ?_
  by_cases hx : F i x
  · simp [hx,hf x hx,he x hx]
  · rw [ite_eq_right hx]
    split
    · exact prod_nonneg fun _ _ => (X.atIndex i).law.1 _
    · exact le_rfl

def copies (E : Event X I) (N : ℕ) : Event X (Fin N × I) :=
  fun i x => ∀ r : Fin N, E i (fun j => x (r,j))

def row (g : Label X I) {N : ℕ} (r : Fin N) : Label X (Fin N × I) :=
  fun i x => g i (fun j => x (r,j))

private lemma row_essential {j : I} (hg : Essential E g j) (hv : Valid E g)
    {N : ℕ} (r : Fin N) : Essential (copies E N) (row g r) (r,j) := by
  intro F h hF hf hh he
  obtain ⟨m,C,hC,hcert⟩ := hv
  obtain ⟨c,hc,_,hF⟩ := hF
  have hpred : ∀ᶠ i in U, ∃ z : Input X I i → X.A i,
      Uses (univ.erase j) z ∧ c ≤ mass (X.p i) (fun x => E i x ∧ g i x = z x) := by
    filter_upwards [hF, mass_of_agreement hf he, hh, hcert] with i hc hr hu hv
    obtain ⟨z,hz,hb⟩ := (replication_theorem _ _ _ _ _ N _ _ _ _ (X.atIndex i).law hC hv).2
      r |>.2 j _ hu
    exact ⟨z,hz,hc.trans (hr.trans hb)⟩
  obtain ⟨z,hz⟩ := late_choice hpred
  exact hg (fun i x => E i x ∧ g i x = z i x) z
    (large_of_bound hc (hz.mono fun _ hi => hi.2))
    (Eventually.of_forall fun _ _ hx => hx.1)
    (hz.mono fun _ hi => hi.1)
    (Eventually.of_forall fun _ _ hx => hx.2)

private lemma rows (he : Large E) (hv : Valid E g) (N : ℕ) :
    Large (copies E N) ∧ ∀ r : Fin N, Valid (copies E N) (row g r) := by
  obtain ⟨c,hc,_,hm⟩ := he
  obtain ⟨m,C,hC,hcert⟩ := hv
  constructor
  · refine large_of_bound (pow_pos hc N) ?_
    filter_upwards [hm,hcert] with i hm hv
    exact (pow_le_pow_left₀ hc.le hm N).trans_eq
      (replication_theorem _ _ _ _ _ N _ _ _ _ (X.atIndex i).law hC hv).1.symm
  · intro r
    refine ⟨m,C,hC,?_⟩
    filter_upwards [hcert] with i hv
    exact ((replication_theorem _ _ _ _ _ N _ _ _ _ (X.atIndex i).law hC hv).2 r).1


/-- Initial disjoint edges and their certified descriptions. -/
structure Seeds (E : Event X I) (k : ℕ) (S : Finset (Finset I))
    (g : Finset I → Label X I) : Prop where
  card : ∀ e ∈ S, e.card = k
  disjoint : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → Disjoint e f
  valid : ∀ e ∈ S, Valid E (g e)
  coords : ∀ e ∈ S, OnCoords (g e) e
  essential : ∀ e ∈ S, ∀ j ∈ e, Essential E (g e) j

lemma Seeds.shrink {k : ℕ} {S : Finset (Finset I)} {u : Finset I → Label X I}
    (h : Seeds E k S u) (hf : Refines F E) : Seeds F k S u :=
  ⟨h.card,h.disjoint,fun e he => (h.valid e he).shrink hf,h.coords,
    fun e he j hj => (h.essential e he j hj).shrink hf⟩

theorem copy_family (he : Large E) (hv : Valid E g) (hg : OnCoords g J)
    (hess : ∀ j ∈ J, Essential E g j) (N : ℕ) :
    ∃ (F : Event X (Fin N × I)) (S : Finset (Finset (Fin N × I)))
      (u : Finset (Fin N × I) → Label X (Fin N × I)), Large F ∧
      Seeds F J.card S u ∧ ∀ r : Fin N, J.image (fun j => (r,j)) ∈ S := by
  obtain ⟨hF,hv'⟩ := rows he hv N
  let D := fun r : Fin N => J.image (fun j => (r,j))
  let S := univ.image D
  have hu (e) : ∃ u : Label X (Fin N × I), e ∈ S →
      Valid (copies E N) u ∧ OnCoords u e ∧ ∀ j ∈ e, Essential (copies E N) u j := by
    by_cases he : e ∈ S
    · obtain ⟨r,_,rfl⟩ := mem_image.mp he
      refine ⟨row g r,fun _ => ⟨hv' r,?_,?_⟩⟩
      · filter_upwards [hg] with i hi x y hxy
        exact hi _ _ (fun j hj => hxy (r,j) (mem_image_of_mem _ hj))
      intro j hj
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
      exact row_essential (hess a ha) hv r
    exact ⟨fun i _ => (X.P i).triv,fun h => (he h).elim⟩
  choose u hu using hu
  refine ⟨copies E N,S,u,hF,⟨?_,?_,fun e he => (hu e he).1,fun e he => (hu e he).2.1,
    fun e he => (hu e he).2.2⟩,fun r => mem_image_of_mem _ (mem_univ r)⟩
  · intro e he
    obtain ⟨r,_,rfl⟩ := mem_image.mp he
    exact card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  intro e he f hf hne
  obtain ⟨r,_,rfl⟩ := mem_image.mp he
  obtain ⟨s,_,rfl⟩ := mem_image.mp hf
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,hab⟩ := mem_image.mp hy
  exact hne (congrArg D (congrArg Prod.fst hab.symm))

end LogRank.GroupClosure
