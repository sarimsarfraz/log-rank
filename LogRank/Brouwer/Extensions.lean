module
public import LogRank.Brouwer.Adjacent

/-! Degrees of interior and boundary faces in the incidence count. -/
@[expose] public section
noncomputable section
namespace LogRank.Brouwer.Orders
open Finset
open scoped Classical

variable {I W L : Type} [LinearOrder L] {s : Orders I W L}
  {X Y : Finset W} {v w : W} {i j : I}

variable [DecidableEq W] [Fintype W]

def extensions (s : Orders I W L) (X : Finset W) :=
  univ.filter fun w => w ∉ X ∧ s.Dominant (insert w X)

@[simp] lemma mem_extensions :
    w ∈ s.extensions X ↔ w ∉ X ∧ s.Dominant (insert w X) := by simp [extensions]

variable [Fintype I]

lemma two_extensions (h : s.Dominant X) (hc : X.card + 1 = Fintype.card I)
    (hv : v ∈ X) (hr : s.RealPoint v) : (s.extensions X).card = 2 := by
  have hn : X.Nonempty := ⟨v,hv⟩
  have hm (i : I) : ∃ w, s.Above X i w ∧
      ∀ y, s.Above X i y → s.score i y ≤ s.score i w := by
    let S := univ.filter (s.Above X i)
    obtain ⟨w,hw,hf⟩ := exists_max_image S (s.score i)
      ⟨_,mem_filter.mpr ⟨mem_univ _,above_boundary hv hr i⟩⟩
    exact ⟨w,(mem_filter.mp hw).2,fun y hy => hf y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩
  choose f ha hf using hm
  have hd (i : I) := (ha i).dominant h (hf i)
  have ho (i : I) : s.owner (insert (f i) X) i = f i := by
    apply owner_eq (mem_insert_self ..)
    intro x hx
    rcases mem_insert.mp hx with he|hx
    · rw [he]
    exact ((ha i).at h hn).trans (s.score_le hx i)
  have he : (s.choices X).image f = s.extensions X := by
    ext w
    constructor
    · intro hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      exact mem_extensions.mpr ⟨(ha i).fresh hi,hd i⟩
    intro hw
    obtain ⟨hw,h'⟩ := mem_extensions.mp hw
    obtain ⟨i,hi⟩ := h'.owns (mem_insert_self ..)
    have ha' := above_owner h' (by rw [card_insert_of_notMem hw,hc]) hi
    exact mem_image.mpr ⟨i,ha'.choice hw h' hn hi,
      s.inj i ((maximal h' hn (ha i)).antisymm (hf i w ha'))⟩
  have hin : Set.InjOn f ↑(s.choices X) := by
    intro i hi j _ hij
    apply (hd i).injective (insert_nonempty ..) (by rw [card_insert_of_notMem ((ha i).fresh hi),hc])
    rw [ho,hij,ho]
  have hh := two_removals (f := s.owner X) (S := univ) (by rw [h.image hn,card_univ,hc])
  rw [h.image hn] at hh
  rw [← he,card_image_of_injOn hin]
  exact hh

variable [DecidableEq I]

def exterior (s : Orders I W L) (i : I) := (univ.erase i).image s.d

omit [Fintype W] in
lemma exterior_mem : w ∈ s.exterior i ↔ ∃ j, j ≠ i ∧ s.d j = w := by
  simp [exterior]

omit [Fintype W] in
lemma exterior_dom (s : Orders I W L) (i : I) : s.Dominant (s.exterior i) := by
  intro w
  by_cases hr : s.RealPoint w
  · refine ⟨i,fun x hx => ?_⟩
    obtain ⟨j,hj,rfl⟩ := exterior_mem.mp hx
    exact (s.high i j hj.symm w hr).le
  unfold RealPoint at hr
  push Not at hr
  obtain ⟨j,rfl⟩ := hr
  exact ⟨j,fun x _ => s.low j x⟩

lemma one_extension (s : Orders I W L) (i : I) :
    (s.extensions (s.exterior i)).card = 1 := by
  obtain ⟨v,hv⟩ := s.point
  let A := univ.filter s.RealPoint
  obtain ⟨u,hu,hm⟩ := exists_max_image A (s.score i)
    ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  have hr := (mem_filter.mp hu).2
  have ht {w : W} (hw : s.RealPoint w) (x : W) (hx : x ∈ s.exterior i) :
      s.score i w < s.score i x := by
    obtain ⟨j,hj,rfl⟩ := exterior_mem.mp hx
    exact s.high i j hj.symm w hw
  have hdom : s.Dominant (insert u (s.exterior i)) := by
    intro w
    by_cases hw : s.RealPoint w
    · refine ⟨i,fun x hx => ?_⟩
      rcases mem_insert.mp hx with rfl|hx
      · exact hm _ (mem_filter.mpr ⟨mem_univ _,hw⟩)
      exact (ht hw _ hx).le
    unfold RealPoint at hw
    push Not at hw
    obtain ⟨j,rfl⟩ := hw
    exact ⟨j,fun x _ => s.low j x⟩
  have hu' : u ∉ s.exterior i := by
    intro h
    exact (ht hr _ h).false
  refine card_eq_one.mpr ⟨u,?_⟩
  ext w
  rw [mem_singleton]
  refine ⟨fun hw => ?_,fun he => he.symm ▸ mem_extensions.mpr ⟨hu',hdom⟩⟩
  obtain ⟨hw,hd⟩ := mem_extensions.mp hw
  obtain ⟨j,hj⟩ := hd u
  have he : j = i := by
    by_contra hn
    have hm' := hj (s.d j) (mem_insert_of_mem (exterior_mem.mpr ⟨j,hn,rfl⟩))
    exact hr j (s.inj j ((s.low j _).antisymm hm'))
  subst j
  have hw' : s.RealPoint w := by
    rintro j rfl
    by_cases hn : j = i
    · subst j
      exact hr i (s.inj i ((s.low i _).antisymm (hj _ (mem_insert_self ..))))
    exact hw (exterior_mem.mpr ⟨j,hn,rfl⟩)
  exact s.inj i ((hm _ (mem_filter.mpr ⟨mem_univ _,hw'⟩)).antisymm (hj _ (mem_insert_self ..)))

end LogRank.Brouwer.Orders
