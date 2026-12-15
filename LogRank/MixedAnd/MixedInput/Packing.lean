module
public import LogRank.MixedAnd.MixedInput.Affine

/-!
# Affine packing with labels

Choose a largest matching realized at one common point of the current
fiber. Fixing the equations of this matching around the original point
shortens the defining lists for every surviving unhit pair.
-/

@[expose] public section
noncomputable section
namespace LogRank.MixedInput.Affine
open Finset PrivateDegree
open scoped Classical

structure Family (I A G L : Type) [AddCommGroup G] where
  N : I → G →+ ZMod 2
  K : Finset A
  rules : A → Finset I
  base : A → G
  labels : A → Finset L
  nonempty : ∀ a ∈ K, (labels a).Nonempty

namespace Family
variable {I A G L : Type} [AddCommGroup G] (D : Family I A G L)
  {E : Finset I} {J : Finset L} {z : G} {l d k : ℕ}

def holds (a : A) := Same D.N (D.rules a) (D.base a)

def Matching (l : ℕ) :=
  ∀ x B, B ⊆ D.K → Separated D.labels B → (∀ a ∈ B, D.holds a x) → B.card ≤ l

def Active (z : G) (E : Finset I) (J : Finset L) (a : A) :=
  a ∈ D.K ∧ Disjoint (D.labels a) J ∧ ∃ x, Same D.N E z x ∧ D.holds a x

def admissible (z : G) (E : Finset I) (J : Finset L) (B : Finset A) :=
  Separated D.labels B ∧ (∀ a ∈ B, Disjoint (D.labels a) J) ∧
    ∃ x, Same D.N E z x ∧ ∀ a ∈ B, D.holds a x

lemma maximum (z : G) (E : Finset I) (J : Finset L) :
    ∃ B ⊆ D.K, D.admissible z E J B ∧
      ∀ B' ⊆ D.K, D.admissible z E J B' → B'.card ≤ B.card := by
  let U := D.K.powerset.filter (D.admissible z E J)
  have h : ∅ ∈ U := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simp [Separated],by simp,z,Same.refl D.N E z,by simp⟩
  obtain ⟨B,hb,hm⟩ := exists_max_image U card ⟨∅,h⟩
  obtain ⟨hb,hs⟩ := mem_filter.mp hb
  exact ⟨B,mem_powerset.mp hb,hs,fun B' h' hs' => hm _ (mem_filter.mpr
    ⟨mem_powerset.mpr h',hs'⟩)⟩

variable [DecidableEq I] [DecidableEq L]

def ShortLists (z : G) (E : Finset I) (J : Finset L) (k : ℕ) :=
  ∀ a, D.Active z E J a → Short D.N E z (D.rules a) (D.base a) k

lemma step (hm : D.Matching l) (hd : ∀ a ∈ D.K, (D.labels a).card ≤ d)
    (he : E ⊆ D.K.biUnion D.rules) (hh : D.ShortLists z E J k) :
    ∃ E' ⊆ D.K.biUnion D.rules, ∃ J' : Finset L,
      E'.card ≤ E.card + l*k ∧ J'.card ≤ J.card + l*d ∧
      ∀ a, D.Active z E' J' a →
        ∃ S, Defines D.N E' z (D.rules a) (D.base a) S ∧ S.card < k := by
  obtain ⟨B,hb,⟨hs,hu,x,hx,ht⟩,hmax⟩ := D.maximum z E J
  have hc := hm x B hb hs ht
  choose! R hr hk using fun a ha => hh a ⟨hb ha,hu a ha,x,hx,ht a ha⟩
  let E' := E ∪ B.biUnion R
  let J' := J ∪ B.biUnion D.labels
  have hU : E ⊆ E' := subset_union_left
  refine ⟨E',union_subset he ?_,J',?_,?_,?_⟩
  · exact biUnion_subset_iff_forall_subset.mpr fun a ha i hi =>
      mem_biUnion.mpr ⟨a,hb ha,(hr a ha).1 hi⟩
  · refine (card_union_le ..).trans (Nat.add_le_add_left
      (card_biUnion_le.trans (le_trans ?_ (Nat.mul_le_mul_right _ hc))) _)
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum hk
  · refine (card_union_le ..).trans (Nat.add_le_add_left
      (card_biUnion_le.trans (le_trans ?_ (Nat.mul_le_mul_right _ hc))) _)
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun a ha => hd _ (hb ha)
  rintro a ⟨ha,hj,w,hw,hwa⟩
  have hj' : Disjoint (D.labels a) J := hj.mono_right subset_union_left
  have hd' (b) (hb : b ∈ B) : Disjoint (D.labels a) (D.labels b) :=
    hj.mono_right fun _ hi => mem_union_right _ (mem_biUnion.mpr ⟨b,hb,hi⟩)
  have hn : a ∉ B := by
    obtain ⟨i,hi⟩ := D.nonempty a ha
    exact fun h => disjoint_left.mp (hd' a h) hi hi
  refine (hh a ⟨ha,hj',w,hw.restrict hU,hwa⟩).loss hU hw hwa hx ?_
  intro t ht' ha'
  apply (card_lt_card (ssubset_insert hn)).not_ge
  refine hmax _ (insert_subset ha hb) ⟨hs.add hd',?_,t,hx.trans (ht'.restrict hU),?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | h
    · exact hj'
    exact hu j h
  intro j hj
  rcases mem_insert.mp hj with rfl | h
  · exact ha'
  refine (hr j h).2 _ (hx.trans (ht'.restrict hU)) ?_
  exact ((ht j h).restrict (hr j h).1).trans (ht'.restrict fun i hi =>
    mem_union_right _ (mem_biUnion.mpr ⟨j,h,hi⟩))


lemma iterate (hm : D.Matching l) (hd : ∀ a ∈ D.K, (D.labels a).card ≤ d)
    (he : E ⊆ D.K.biUnion D.rules) (hh : D.ShortLists z E J k) :
    ∃ E' ⊆ D.K.biUnion D.rules, ∃ J' : Finset L,
      E'.card ≤ E.card + l*k^2 ∧ J'.card ≤ J.card + l*d*(k+1) ∧
      ∀ a, ¬D.Active z E' J' a := by
  induction k generalizing E J with
  | zero =>
    obtain ⟨S,hs,T,hc,ht,ha⟩ := D.step hm hd he hh
    refine ⟨S,hs,T,by simpa using hc,by simpa using ht,fun a h => ?_⟩
    obtain ⟨_,_,hn⟩ := ha a h
    omega
  | succ k ih =>
    obtain ⟨S,hs,T,hc,ht,ha⟩ := D.step hm hd he hh
    have hh' : D.ShortLists z S T k := by
      intro a h
      obtain ⟨B,hb,hb'⟩ := ha a h
      exact ⟨B,hb,by omega⟩
    obtain ⟨R,hr,W,hw,hb,hn⟩ := ih hs hh'
    refine ⟨R,hr,W,hw.trans ?_,hb.trans ?_,hn⟩
    · ring_nf at hc ⊢
      omega
    ring_nf at ht ⊢
    omega

/-- For affine sets specified by public parity equations, codimension
at most k means the set has at least a 2^(-k) fraction of all points. -/
theorem packing [Fintype G] (hm : D.Matching l) (hd : ∀ a ∈ D.K, (D.labels a).card ≤ d)
    (hk : ∀ a ∈ D.K, Fintype.card G ≤ (fiber D.N (D.rules a) (D.base a)).card * 2^k)
    (z : G) :
    ∃ E ⊆ D.K.biUnion D.rules, ∃ J : Finset L, E.card ≤ l*k^2 ∧ J.card ≤ l*d*(k+1) ∧
      ∀ a ∈ D.K, (∃ x, Same D.N E z x ∧ D.holds a x) → ¬Disjoint (D.labels a) J := by
  have h : D.ShortLists z ∅ ∅ k := fun a ha => initial z (hk a ha.1)
  obtain ⟨E,he,J,hc,hj,hn⟩ := D.iterate hm hd (empty_subset _) h
  exact ⟨E,he,J,by simpa using hc,by simpa using hj,fun a ha hx hd => hn a ⟨ha,hd,hx⟩⟩

end Family
end LogRank.MixedInput.Affine
