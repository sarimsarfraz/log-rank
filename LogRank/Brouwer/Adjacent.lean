module
public import LogRank.Brouwer.Orders

/-! Each redundant coordinate yields one extension of a dominant set. -/
@[expose] public section
noncomputable section
namespace LogRank.Brouwer.Orders
open Finset
open scoped Classical

variable {I W L : Type} [LinearOrder L] {s : Orders I W L}
  {X Y : Finset W} {v w : W} {i j : I}

def Above (s : Orders I W L) (X : Finset W) (i : I) (w : W) : Prop :=
  ∀ j, j ≠ i → s.score j (s.owner X j) < s.score j w

lemma above_boundary (hv : v ∈ X) (hr : s.RealPoint v) (i : I) :
    s.Above X i (s.d i) :=
  fun j hj => (s.score_le hv j).trans_lt (s.high j i hj v hr)

lemma Above.at (ha : s.Above X i w) (h : s.Dominant X) (hx : X.Nonempty) :
    s.score i w ≤ s.score i (s.owner X i) := by
  obtain ⟨j,hj⟩ := h.min hx w
  by_cases he : j = i
  · exact he ▸ hj
  exact ((ha j he).not_ge hj).elim

variable [DecidableEq W]

lemma Above.unchanged (ha : s.Above X i w) (hx : X.Nonempty) (hj : j ≠ i) :
    s.owner (insert w X) j = s.owner X j := by
  apply owner_eq (mem_insert_of_mem (s.owner_mem hx j))
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact (ha _ hj).le
  exact s.score_le hz j

lemma Above.dominant (ha : s.Above X i w) (h : s.Dominant X)
    (hm : ∀ y, s.Above X i y → s.score i y ≤ s.score i w) :
    s.Dominant (insert w X) := by
  intro y
  by_cases hy : s.Above X i y
  · refine ⟨i,fun x hx => ?_⟩
    rcases mem_insert.mp hx with rfl|hx
    · exact hm y hy
    exact (hy.at h ⟨_,hx⟩).trans (s.score_le hx i)
  unfold Above at hy
  push Not at hy
  obtain ⟨j,hj,hy⟩ := hy
  refine ⟨j,fun x hx => ?_⟩
  rcases mem_insert.mp hx with rfl|hx
  · exact hy.trans (ha j hj).le
  exact hy.trans (s.score_le hx j)

variable [Fintype I]

lemma above_owner (h : s.Dominant (insert w X)) (hc : (insert w X).card = Fintype.card I)
    (he : s.owner (insert w X) i = w) : s.Above X i w := by
  intro j hj
  by_contra! hh
  have he' : s.owner (insert w X) j = w := by
    apply owner_eq (mem_insert_self ..)
    intro x hmem
    rcases mem_insert.mp hmem with rfl|hm
    · exact le_rfl
    exact hh.trans (s.score_le hm j)
  exact hj (h.injective (insert_nonempty ..) hc (he'.trans he.symm))

omit [Fintype I] in
lemma maximal (h : s.Dominant (insert w X)) (hx : X.Nonempty)
    (hy : s.Above X i v) : s.score i v ≤ s.score i w := by
  obtain ⟨j,hj⟩ := h v
  by_cases he : j = i
  · exact he ▸ hj _ (mem_insert_self ..)
  exact ((hy j he).not_ge (hj _ (mem_insert_of_mem (s.owner_mem hx _)))).elim

variable [DecidableEq I]

def choices (s : Orders I W L) (X : Finset W) : Finset I :=
  removals univ (s.owner X) X

lemma Above.fresh (ha : s.Above X i w) (hi : i ∈ s.choices X) : w ∉ X := by
  intro hw
  obtain ⟨_,he⟩ := mem_removals.mp hi
  obtain ⟨j,hj,he'⟩ := mem_image.mp (he.symm ▸ hw : w ∈ (univ.erase i).image (s.owner X))
  exact (ha j (mem_erase.mp hj).1).ne (congrArg _ he')

lemma Above.choice (ha : s.Above X i w) (hw : w ∉ X)
    (h : s.Dominant (insert w X)) (hx : X.Nonempty)
    (he : s.owner (insert w X) i = w) : i ∈ s.choices X := by
  refine mem_removals.mpr ⟨mem_univ _,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact s.owner_mem hx _
  intro hz
  obtain ⟨j,hj⟩ := h.owns (mem_insert_of_mem hz)
  have hne : j ≠ i := by
    rintro rfl
    exact hw ((hj.symm.trans he) ▸ hz)
  exact mem_image.mpr ⟨j,mem_erase.mpr ⟨hne,mem_univ _⟩,
    (ha.unchanged hx hne).symm.trans hj⟩

end LogRank.Brouwer.Orders
