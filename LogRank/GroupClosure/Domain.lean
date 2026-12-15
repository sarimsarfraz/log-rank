module
public import LogRank.GroupClosure.Model

/-! Positive events, refinements and stability of certificates. -/

@[expose] public section
noncomputable section
open scoped Classical
open Filter Finset

namespace LogRank.GroupClosure
variable {X : Model} {I : Type}

def Refines (F E : Event X I) : Prop :=
  ∀ᶠ i in U, ∀ x, F i x → E i x

def Agrees (E : Event X I) (g h : Label X I) : Prop :=
  ∀ᶠ i in U, ∀ x, E i x → g i x = h i x

def OnCoords (g : Label X I) (J : Finset I) : Prop := ∀ᶠ i in U, Uses J (g i)

variable {E F H : Event X I} {g h r : Label X I} {J K : Finset I}

lemma Refines.refl (E : Event X I) : Refines E E :=
  Eventually.of_forall fun _ _ he => he

lemma Refines.trans (h₁ : Refines H F) (h₂ : Refines F E) : Refines H E :=
  (Eventually.and h₁ h₂).mono fun _ hi x hx => hi.2 x (hi.1 x hx)

lemma Agrees.refl (E : Event X I) (g : Label X I) : Agrees E g g :=
  Eventually.of_forall fun _ _ _ => rfl

lemma Agrees.symm (hg : Agrees E g h) : Agrees E h g :=
  Eventually.mono hg fun _ hi x hx => (hi x hx).symm

lemma Agrees.trans (h₁ : Agrees E g h) (h₂ : Agrees E h r) : Agrees E g r :=
  (Eventually.and h₁ h₂).mono fun _ hi x hx => (hi.1 x hx).trans (hi.2 x hx)

lemma Agrees.shrink (he : Agrees E g h) (hf : Refines F E) : Agrees F g h :=
  (Eventually.and hf he).mono fun _ hi x hx => hi.2 x (hi.1 x hx)

lemma OnCoords.univ (g : Label X I) [Fintype I] : OnCoords g Finset.univ := by
  exact Eventually.of_forall fun _ x y he => congrArg _ (funext fun j => he j (mem_univ j))

lemma OnCoords.mono (hg : OnCoords g J) (hj : J ⊆ K) : OnCoords g K :=
  Eventually.mono hg fun _ hi x y he => hi x y fun j h => he j (hj h)

variable [Fintype I] [DecidableEq I]

def Large (E : Event X I) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ i in U, c ≤ mass (X.p i) (E i)

def Valid (E : Event X I) (g : Label X I) : Prop :=
  ∃ m : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in U, KeyCert (X.key i) (X.p i) (E i) (g i) m C

lemma large_of_bound {c : ℝ} (hc : 0 < c) (h : ∀ᶠ i in U, c ≤ mass (X.p i) (E i)) :
    Large E :=
  ⟨min c 1, lt_min hc zero_lt_one, min_le_right _ _, h.mono fun _ he => (min_le_left _ _).trans he⟩

lemma Large.eventually_exists (he : Large E) : ∀ᶠ i in U, ∃ x, E i x := by
  obtain ⟨c, hc, _, h⟩ := he
  filter_upwards [h] with i hi
  by_contra! hn
  simp [mass, hn] at hi
  exact hc.not_ge hi

lemma Large.exists (he : Large E) {P : ∀ i, Input X I i → Prop}
    (h : ∀ᶠ i in U, ∀ x, E i x → P i x) : ∃ i x, P i x := by
  obtain ⟨i, ⟨x,hx⟩, hi⟩ := (he.eventually_exists.and h).exists
  exact ⟨i, x, hi x hx⟩

lemma Valid.transfer (hg : Valid E g) (hf : Refines F E) (he : Agrees F g h) :
    Valid F h := by
  obtain ⟨m, C, hC, hg'⟩ := hg
  refine ⟨m, C, hC, ?_⟩
  filter_upwards [hg', hf, he] with i hi hf he
  obtain ⟨j, ok, Y, ho, hsucc, hdom⟩ := hi
  refine ⟨j, fun x u => F i x ∧ ok x u, Y, ?_, ?_, ?_⟩
  · rintro x u ⟨hx, hu⟩
    exact ⟨hx, (ho x u hu).2.1.trans (he x hx), (ho x u hu).2.2⟩
  · intro x hx
    simpa only [hx, true_and] using hsucc x (hf x hx)
  · intro y
    refine le_trans ?_ (hdom y)
    refine sum_le_sum fun x _ => sum_le_sum fun u _ => ?_
    have pos {L : Type} [Fintype L] (z : L → X.A i) : 0 ≤ iid (X.p i) z :=
      prod_nonneg fun _ _ => (X.atIndex i).law.1 _
    by_cases hx : F i x
    · simp only [hx, true_and, le_refl]
    · simp only [hx, false_and, ↓reduceIte]
      split
      · exact mul_nonneg (pos x) (pos u)
      · exact le_rfl

lemma Valid.shrink (hg : Valid E g) (hf : Refines F E) : Valid F g :=
  hg.transfer hf (.refl _ _)

lemma cert_mono {C D : ℝ} {m : ℕ}
    (hg : ∀ᶠ i in U, KeyCert (X.key i) (X.p i) (E i) (g i) m C) (h : C ≤ D) :
    ∀ᶠ i in U, KeyCert (X.key i) (X.p i) (E i) (g i) m D := by
  filter_upwards [hg] with i hi
  obtain ⟨j, ok, Y, ho, hsucc, hdom⟩ := hi
  refine ⟨j, ok, Y, ho, fun x hx => (hsucc x hx).trans ?_, fun y => (hdom y).trans ?_⟩
  · apply mul_le_mul_of_nonneg_right h
    refine sum_nonneg fun u _ => ?_
    split
    · exact prod_nonneg fun _ _ => (X.atIndex i).law.1 _
    · exact le_rfl
  · exact mul_le_mul_of_nonneg_right h (prod_nonneg fun _ _ => (X.atIndex i).law.1 _)



/-- Pointwise support of each label on the event. -/
def Supported (E : Event X I) (g : Label X I) : Prop :=
  ∀ᶠ i in U, ∀ x, E i x → g i x ∈ (X.atIndex i).S

/-- Remove only zero-weight visible inputs. -/
def Positive (E : Event X I) : Prop :=
  ∀ᶠ i in U, ∀ x, E i x → 0 < iid (X.p i) x

omit [DecidableEq I] in
lemma Positive.shrink (h : Positive E) (hf : Refines F E) : Positive F :=
  (Eventually.and hf h).mono fun _ hi x hx => hi.2 x (hi.1 x hx)

omit [Fintype I] [DecidableEq I] in
lemma Supported.shrink (h : Supported E g) (hf : Refines F E) : Supported F g :=
  (Eventually.and hf h).mono fun _ hi x hx => hi.2 x (hi.1 x hx)

lemma Large.positive (hE : Large E) :
    ∃ F, Large F ∧ Refines F E ∧ Positive F := by
  obtain ⟨c,hc,_,h⟩ := hE
  refine ⟨fun i x => E i x ∧ 0 < iid (X.p i) x, large_of_bound hc ?_,
    Eventually.of_forall (fun _ _ hx => hx.1), Eventually.of_forall (fun _ _ hx => hx.2)⟩
  filter_upwards [h] with i h
  refine h.trans_eq (sum_congr rfl fun x _ => ?_)
  rcases (Parent.iid_nonneg (X.atIndex i).law.1 x).eq_or_lt with hx|hx
  · simp [← hx]
  simp [hx]

lemma Valid.supported (hg : Valid E g) (hP : Positive E) : Supported E g := by
  obtain ⟨m,C,_,h⟩ := hg
  filter_upwards [h,hP] with i hi hP x hx
  obtain ⟨i₀,ok,Y,hY,hs,hdom⟩ := hi
  apply ((X.atIndex i).supp _).mpr
  intro he
  have hu : ∃ u, ok x u ∧ 0 < iid (X.p i) u := by
    by_contra! hn
    have hz : ∑ u, (if ok x u then iid (X.p i) u else 0) = 0 := by
      refine sum_eq_zero fun u _ => ?_
      split
      next ho => exact le_antisymm (hn u ho) (Parent.iid_nonneg (X.atIndex i).law.1 u)
      rfl
    have h := hs x hx
    rw [hz,mul_zero] at h
    exact one_ne_zero (le_antisymm h zero_le_one)
  obtain ⟨u,ho,hu⟩ := hu
  have ht : iid (X.p i) (Y x u) = 0 := by
    unfold iid
    apply prod_eq_zero (mem_univ i₀)
    rw [(hY x u ho).2.1]
    exact he
  let f := fun z v => if ok z v ∧ Y z v = Y x u then iid (X.p i) z * iid (X.p i) v else 0
  have hn (z v) : 0 ≤ f z v := by
    dsimp only [f]
    split
    · exact mul_nonneg (Parent.iid_nonneg (X.atIndex i).law.1 _) (Parent.iid_nonneg (X.atIndex i).law.1 _)
    exact le_rfl
  have hpos : 0 < f x u := by simp only [f,ho,and_self,ite_true]; exact mul_pos (hP x hx) hu
  have hm : 0 < ∑ z, ∑ v, f z v :=
    hpos.trans_le ((single_le_sum (f := f x) (fun v _ => hn x v) (mem_univ _)).trans
      (single_le_sum (f := fun z => ∑ v, f z v) (fun z _ => sum_nonneg fun v _ => hn z v)
        (mem_univ _)))
  exact (hm.trans_le (hdom _)).ne (by rw [ht,mul_zero])

lemma OnCoords.omits {i : I} (hg : OnCoords g J) (hi : i ∉ J) :
    OnCoords g (Finset.univ.erase i) :=
  hg.mono fun _ hj => mem_erase.mpr ⟨fun he => hi (he ▸ hj), mem_univ _⟩

end LogRank.GroupClosure
