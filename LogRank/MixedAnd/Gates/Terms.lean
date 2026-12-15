module
public import LogRank.MixedAnd.Gates.Disjoint

/-!
# One-sided bounds for terms and their holes

At a positive term, its constrained coordinates meet every sensitive
block. If the term was just activated, at least one such coordinate
has been used, leaving at most w-1 fresh positions to charge.
-/

@[expose] public section
noncomputable section
namespace LogRank.Gates
open Finset
open scoped Classical

variable {I : Type} [DecidableEq I] {f : Cube I → Bool} {w : ℕ}

omit [DecidableEq I] in
private lemma missing {x v : Cube I} {S : Finset I}
    (he : ∀ z, f z = true ↔ ∀ i ∈ S, z i = v i) (hx : f x = false) :
    ∃ i ∈ S, x i ≠ v i := by
  by_contra! h
  exact Bool.false_ne_true (hx.symm.trans ((he x).mpr h))

private lemma touches {x v : Cube I} {S L : Finset I}
    (he : ∀ z, f z = true ↔ ∀ i ∈ S, z i = v i) (hx : f x = true)
    (hn : f (flip x L) ≠ f x) : ∃ i ∈ S, i ∈ L := by
  by_contra! h
  refine hn (((he _).mpr ?_).trans hx.symm)
  intro i hi
  simp [flip,h i hi,(he x).mp hx i hi]

lemma Term.negative (h : Term f w) : Bound f false 1 := by
  obtain ⟨S,_,v,he⟩ := h
  intro x hx A K L p hp
  obtain ⟨i,hi,hn⟩ := missing he hx
  have hl (a) (ha : a ∈ K) : i ∈ L a := by
    have hn' := hp.active a ha
    rw [hx] at hn'
    have hv := (he _).mp (Bool.eq_true_of_not_eq_false hn') i hi
    by_contra hh
    simp [flip,hh,hn] at hv
  simpa [filter_true_of_mem hl] using hp.through i

lemma Term.positive (h : Term f w) : Bound f true w := by
  obtain ⟨S,hS,v,he⟩ := h
  intro x hx A K L p hp
  exact (hp.hit (fun a ha => touches he hx (hp.active a ha))).trans (Nat.cast_le.mpr hS)

lemma Term.fresh (h : Term f w) : Fresh f (w-1) := by
  obtain ⟨S,hS,v,he⟩ := h
  intro x B hx hy A K L p hp hd
  obtain ⟨i,hi,hn⟩ := missing he hx
  have hiB : i ∈ B := by
    by_contra hh
    have hv := (he _).mp hy i hi
    simp [flip,hh,hn] at hv
  have hc : (S.erase i).card ≤ w-1 := by rw [card_erase_of_mem hi]; omega
  refine (hp.hit (S := S.erase i) ?_).trans (Nat.cast_le.mpr hc)
  intro a ha
  obtain ⟨j,hj,hl⟩ := touches he hy (hp.active a ha)
  exact ⟨j,mem_erase.mpr ⟨fun h => disjoint_left.mp (hd _ ha) hl (h.symm ▸ hiB),hj⟩,hl⟩

theorem DisjointDNF.bounds (h : DisjointDNF f w) (hw : 1 ≤ w) :
    Bound f false (2*w-1) ∧ Bound f true w := by
  obtain ⟨J,T,G,hor,ht⟩ := h
  refine ⟨?_,hor.positive (fun i hi => (ht _ hi).positive)⟩
  exact (hor.negative_fresh (fun _ h => (ht _ h).negative)
    (fun _ h => (ht _ h).fresh)).weaken (by omega)

theorem NegativeGates.bounds (h : NegativeGates f w) (hw : 1 ≤ w) :
    Bound f false (5*w-2) ∧ Bound f true (2*w-1) := by
  obtain ⟨J,T,G,hor,ht⟩ := h
  have hf (j) (hj : j ∈ T) : Bound (G j) false w := by
    simpa using ((ht j hj).bounds hw).2.complement
  have hg (j) (hj : j ∈ T) : Bound (G j) true (2*w-1) := by
    simpa using ((ht j hj).bounds hw).1.complement
  exact ⟨(hor.negative hf hg).weaken (by omega),hor.positive hg⟩

end LogRank.Gates
