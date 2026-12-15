module
public import LogRank.Closure.Family

/-! Replicate a maximal description and take the sum of the designated
labels as the fixed total used in the closure construction. -/

@[expose] public section
noncomputable section
open scoped Classical
open Filter Finset
namespace LogRank.Closure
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

private lemma Essential.add {j : I} (hg : Essential E g j)
    (hh : OnCoords h (univ.erase j)) :
    Essential E (g+h) j := by
  intro F t hF hf ht he
  refine hg F (t-h) hF hf (ht.sub hh) ?_
  filter_upwards [he] with i he x hx
  exact eq_sub_of_add_eq (he x hx)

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
    obtain ⟨z,hz,hb⟩ := (replication_theorem _ _ _ N _ _ _ _ (X.atIndex i).law hC hv).2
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
      (replication_theorem _ _ _ N _ _ _ _ (X.atIndex i).law hC hv).1.symm
  · intro r
    refine ⟨m,C,hC,?_⟩
    filter_upwards [hcert] with i hv
    exact ((replication_theorem _ _ _ N _ _ _ _ (X.atIndex i).law hC hv).2 r).1

theorem copy_family (he : Large E) (hv : Valid E g) (hg : OnCoords g J)
    (hess : ∀ j ∈ J, Essential E g j) (N : ℕ) :
    ∃ (F : Event X (Fin N × I)) (Z : Label X (Fin N × I)), Large F ∧
      ∀ r : Fin N, J.image (fun j => (r,j)) ∈ family F Z J.card := by
  obtain ⟨hF,hv'⟩ := rows he hv N
  refine ⟨copies E N, ∑ r : Fin N, row g r, hF, fun r => mem_family.mpr ?_⟩
  let R := ∑ t ∈ univ.erase r, row g t
  let D := J.image fun j => (r,j)
  have hr : OnCoords (row g r) D := by
    filter_upwards [hg] with i hu x y hxy
    exact hu _ _ fun j hj => hxy (r,j) (mem_image_of_mem _ hj)
  have hR : OnCoords R Dᶜ := by
    filter_upwards [hg] with i hu x y hxy
    unfold R
    rw [Finset.sum_apply i, Finset.sum_apply x, Finset.sum_apply y]
    refine sum_congr rfl fun t ht => hu _ _ fun j _ => hxy (t,j) ?_
    apply mem_compl.mpr
    intro hm
    obtain ⟨_,_,heq⟩ := mem_image.mp hm
    exact (mem_erase.mp ht).1 (congrArg Prod.fst heq.symm)
  rw [← add_sum_erase univ (fun t => row g t) (mem_univ r)]
  refine ⟨card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), ?_,
    row g r, hv' r, hr, R, hR, .refl _ _⟩
  intro p hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  exact (row_essential (hess j hj) hv r).add
    (hR.omits (fun h => (mem_compl.mp h) (mem_image_of_mem _ hj)))

end LogRank.Closure
