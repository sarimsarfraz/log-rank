module
public import LogRank.Closure.Change

/-! Essentiality forces a repartition. The common remainder also supplies
each new edge's complementary function. -/

@[expose] public section
noncomputable section
open scoped Classical
open Filter Finset
namespace LogRank.Closure
variable {X : Model} {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}
variable {E : Event X I} {Z g h a b r : Label X I} {J K L : Finset I}

lemma OnCoords.omits {i : I} (hg : OnCoords g J) (hi : i ∉ J) :
    OnCoords g (Finset.univ.erase i) :=
  hg.mono fun _ hj => mem_erase.mpr ⟨fun he => hi (he ▸ hj), mem_univ _⟩

private lemma partition (he : Large E) (hess : ∀ j ∈ L, Essential E Z j)
    (hL : L.card = k+k) (ha : OnCoords a J) (hb : OnCoords b K)
    (hj : J.card ≤ k) (hk : K.card ≤ k) (hr : OnCoords r Lᶜ)
    (hz : Agrees E Z (a+b+r)) :
    Disjoint J K ∧ J ∪ K = L ∧ J.card = k ∧ K.card = k := by
  have hs : L ⊆ J ∪ K := by
    intro j hj
    by_contra hn
    have h₁ := ha.omits (i := j) fun hm => hn (mem_union_left _ hm)
    have h₂ := hb.omits (i := j) fun hm => hn (mem_union_right _ hm)
    have h₃ := hr.omits (i := j) fun hm => (mem_compl.mp hm) hj
    exact hess j hj E _ he (.refl E) ((h₁.add h₂).add h₃) hz
  have h₁ := card_union_le J K
  have h₂ := card_le_card hs
  exact ⟨card_union_eq_card_add_card.mp (by omega),
    (eq_of_subset_of_card_le hs (by omega)).symm, by omega, by omega⟩

private lemma after_change (hm : Maximal X k) (he : Large E)
    (hess : ∀ j ∈ L, Essential E Z j) (hL : L.card = k+k)
    (va : Valid E a) (vb : Valid E b) (hr : OnCoords r Lᶜ)
    (hz : Agrees E Z (a+b+r)) :
    ∃ (F : Event X I) (J K : Finset I) (a' b' : Label X I),
      Large F ∧ Refines F E ∧ Disjoint J K ∧ J ∪ K = L ∧ J.card = k ∧ K.card = k ∧
      Piece F Z J a' ∧ Piece F Z K b' ∧ Agrees F a a' ∧ Agrees F b b' := by
  obtain ⟨F,a',J,hF,hf,ha,ea,hj⟩ := hm.extract he va
  obtain ⟨H,b',K,hH,hh,hb,eb,hk⟩ := hm.extract hF (vb.shrink hf)
  have hsub := hh.trans hf
  have ea' := ea.shrink hh
  have hz' : Agrees H Z (a'+b'+r) := by
    filter_upwards [hz.shrink hsub, ea', eb] with i hu hv hw x hx
    simpa only [Pi.add_apply, hv x hx, hw x hx] using hu x hx
  obtain ⟨hd, hu, hj', hk'⟩ :=
    partition hH (fun j hj => (hess j hj).shrink hsub) hL ha hb hj hk hr hz'
  refine ⟨H,J,K,a',b',hH,hsub,hd,hu,hj',hk',?_,?_,ea',eb⟩
  · refine ⟨va.transfer hsub ea', ha, b'+r, ?_, ?_⟩
    · refine OnCoords.add (hb.mono ?_) (hr.mono ?_)
      · exact fun i hi => mem_compl.mpr fun hj => disjoint_left.mp hd hj hi
      · rw [← hu,compl_union]
        exact inter_subset_left
    · rwa [← add_assoc]
  · refine ⟨vb.transfer hsub eb, hb, a'+r, ?_, ?_⟩
    · refine OnCoords.add (ha.mono ?_) (hr.mono ?_)
      · exact fun i hi => mem_compl.mpr (disjoint_left.mp hd hi)
      · rw [← hu,compl_union]
        exact inter_subset_right
    · rwa [← add_assoc, add_comm b' a']

/-- Any two disjoint maximal pieces admit new maximal pieces on exactly a
partition of the original coordinates, with separated phase products. -/
lemma repartition [Nonempty I] (hm : Maximal X k) (he : Large E)
    (hg : Piece E Z J g) (hh : Piece E Z K h)
    (hj : J.card = k) (hk : K.card = k) (hd : Disjoint J K)
    (hess : ∀ j ∈ J ∪ K, Essential E Z j) :
    ∃ (F : Event X I) (A B : Finset I) (a b : Label X I),
      Large F ∧ Refines F E ∧ Disjoint A B ∧ A ∪ B = J ∪ K ∧ A.card = k ∧ B.card = k ∧
      Piece F Z A a ∧ Piece F Z B b ∧ Apart F g h a b := by
  obtain ⟨H,r,hH,hs,hr,hz⟩ := hg.remainder hh hd he
  obtain ⟨F,a,b,hF,hf,va,vb,hab,hsep⟩ :=
    change_pair hH (hg.valid.shrink hs) (hh.valid.shrink hs) hg.coords hh.coords hd
  have hz' : Agrees F Z (a+b+r) := by
    filter_upwards [hz.shrink hf,hab] with i h₁ h₂ x hx
    exact (h₁ x hx).trans (congrArg (· + r i x) (h₂ x hx))
  have hsub := hf.trans hs
  have hL : (J ∪ K).card = k+k := by rw [card_union_of_disjoint hd, hj, hk]
  obtain ⟨D,A,B,a',b',hD,hs',hd',hu,hA,hB,ha,hb,ea,eb⟩ :=
    after_change hm hF (fun i hi => (hess i hi).shrink hsub) hL va vb hr hz'
  exact ⟨D,A,B,a',b',hD,hs'.trans hsub,hd',hu,hA,hB,ha,hb,(hsep.shrink hs').change ea eb⟩

end LogRank.Closure
