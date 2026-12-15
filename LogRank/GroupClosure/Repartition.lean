module
public import LogRank.GroupClosure.Store

/-!
# Repartitioning a pair of disjoint stored edges

The pair key, together with one old label, recovers the other label off
a negligible event. Thus the two new labels cannot omit any coordinate
essential to either old one. Maximality makes the new supports disjoint
and of equal size. Maximality of the finer layout then supplies storage.
-/

@[expose] public section
noncomputable section
namespace LogRank.GroupClosure
open Filter Finset
open scoped Classical

variable {X : Model} {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}
  {E : Event X I} {V : Finset (Finset I)} {w : Finset I → Label X I}
  {a b g h : Label X I} {e f J K : Finset I}

lemma Piece.cover (hg : Piece E V w e g) (hh : Piece E V w f h)
    (he : Large E) (hd : Disjoint e f) (hs : SameKey E g h a b)
    (ha : OnCoords a J) (hb : OnCoords b K) : e ⊆ J ∪ K := by
  obtain ⟨dec,hdec⟩ := decoder X
  obtain ⟨F,hF,hf,hgood⟩ := hg.valid.avoid_pair hh.valid hg.coords hh.coords hd hdec he
  intro j hj
  by_contra hn
  let pred : Label X I := fun i x => dec i (h i x) (X.key i (a i x) + X.key i (b i x))
  refine hg.essential j hj F pred hF hf ?_ ?_
  · have hu := hh.coords.omits (disjoint_left.mp hd hj)
    have hv := ha.omits (i := j) (fun hm => hn (mem_union_left _ hm))
    have hw := hb.omits (i := j) (fun hm => hn (mem_union_right _ hm))
    filter_upwards [hu,hv,hw] with i hu hv hw x y hxy
    unfold pred
    rw [hu x y hxy,hv x y hxy,hw x y hxy]
  filter_upwards [hgood,hs.shrink hf] with i hgood hs x hx
  unfold pred
  rw [← hs x hx]
  exact (not_not.mp (hgood x hx)).symm

lemma Piece.forced_partition (hg : Piece E V w e g) (hh : Piece E V w f h)
    (he : Large E) (hd : Disjoint e f) (hs : SameKey E g h a b)
    (ha : OnCoords a J) (hb : OnCoords b K) (hj : e.card = k) (hk : f.card = k)
    (hj' : J.card ≤ k) (hk' : K.card ≤ k) :
    Disjoint J K ∧ J ∪ K = e ∪ f ∧ J.card = k ∧ K.card = k := by
  have hs₁ := hg.cover hh he hd hs ha hb
  have hs₂ := hh.cover hg he hd.symm hs.flip hb ha
  rw [union_comm] at hs₂
  have hs' := union_subset hs₁ hs₂
  have h₁ := card_union_le J K
  have h₂ := card_le_card hs'
  rw [card_union_of_disjoint hd,hj,hk] at h₂
  exact ⟨card_union_eq_card_add_card.mp (by omega),
    (eq_of_subset_of_card_le hs' (by rw [card_union_of_disjoint hd]; omega)).symm,
    by omega,by omega⟩

/-- A certified pair with the same full character product as two disjoint
maximal pieces admits stored descriptions on a partition of exactly the
old coordinates. The two agreements transfer any tests on actual labels. -/
theorem repartition (hm : Maximal X k) (he : Large E) (hv : Blocks E V w)
    (hi : Indivisible E V w) (hg : Piece E V w e g) (hh : Piece E V w f h)
    (hj : e.card = k) (hk : f.card = k) (hd : Disjoint e f)
    (va : Valid E a) (vb : Valid E b) (hs : SameKey E g h a b) :
    ∃ (F : Event X I) (J K : Finset I) (a' b' : Label X I),
      Large F ∧ Refines F E ∧ Disjoint J K ∧ J ∪ K = e ∪ f ∧ J.card = k ∧ K.card = k ∧
      Piece F V w J a' ∧ Piece F V w K b' ∧ Agrees F a a' ∧ Agrees F b b' := by
  obtain ⟨F,a',J,hF,hf,ha,ea,esa⟩ := minimal he a
  obtain ⟨R,b',K,hR,hr,hb,eb,esb⟩ := minimal hF b
  have hj' := hm J.card ⟨I,inferInstance,inferInstance,F,a',J,hF,va.transfer hf ea,ha,esa,rfl⟩
  have hk' := hm K.card ⟨I,inferInstance,inferInstance,R,b',K,hR,vb.transfer (hr.trans hf) eb,
    hb,esb,rfl⟩
  obtain ⟨D,hD,hd',hp⟩ := hR.positive
  have hdf := hd'.trans hr
  have hde := hdf.trans hf
  have ea' := ea.shrink hdf
  have eb' := eb.shrink hd'
  have hkey := (hs.shrink hde).transfer ea' eb'
  obtain ⟨hdis,hu,heJ,hfK⟩ := (hg.shrink hde).forced_partition (hh.shrink hde)
    hD hd hkey ha hb hj hk hj' hk'
  have va' := va.transfer hde ea'
  have vb' := vb.transfer hde eb'
  obtain ⟨H,hH,heq⟩ := (hg.shrink hde).combine (hh.shrink hde) (hv.shrink hde) hd hkey
  have hu' := hg.aligned.union hh.aligned
  rw [← hu] at heq hu'
  obtain ⟨hJ,hK,L,hL,hl,stoA,stoB⟩ := heq.store_both hD hH (hv.shrink hde)
    (hi.shrink hde) hu' hdis ha hb (va'.supported hp) (vb'.supported hp)
  exact ⟨L,J,K,a',b',hL,hl.trans hde,hdis,hu,heJ,hfK,
    ⟨va'.shrink hl,ha,fun j hj => (esa j hj).shrink (hl.trans hdf),hJ,stoA⟩,
    ⟨vb'.shrink hl,hb,fun j hj => (esb j hj).shrink (hl.trans hd'),hK,stoB⟩,
    ea'.shrink hl,eb'.shrink hl⟩

end LogRank.GroupClosure
