module
public import LogRank.MatchingCover.CompressionHigh

/-!
# Replacing one edge-predicate class

Take the bits on one class of equal or complementary edge predicates
from a second perfect matching. All other bits retain their original
values. When the class avoids the high incidences, every vertex takes
all its usable bits from the same matching. The result is perfect.
-/

@[expose] public section
noncomputable section
namespace LogRank.MatchingCover.Compression
open Finset Matching
open scoped Classical

variable {V E : Type} [Fintype E] (G : Network V E) {e j k : E}

def Agree (e j : E) := ∀ M : PM G, e ∈ M.val ↔ j ∈ M.val

def Opposite (e j : E) := ∀ M : PM G, e ∈ M.val ↔ j ∉ M.val

def Related (e j : E) := Agree G e j ∨ Opposite G e j

lemma related_next (h : Related G e j) (ho : Opposite G j k) : Related G e k := by
  rcases h with h | h
  · exact .inr fun M => (h M).trans (ho M)
  exact .inl fun M => (h M).trans ((not_congr (ho M)).trans not_not)

lemma two_edges {v : V} (hc : (active G v).card ≤ 2) (hj : j ∈ active G v)
    (hk : k ∈ active G v) (hne : j ≠ k) : Opposite G j k := by
  have hpair : ({j,k} : Finset E) = active G v :=
    eq_of_subset_of_card_le (insert_subset hj (singleton_subset_iff.mpr hk))
      (by simpa [hne])
  intro M
  obtain ⟨a,ha⟩ := card_eq_one.mp (M.property v)
  have hm : a ∈ M.val ∩ incident G v := ha.symm ▸ mem_singleton_self a
  have ht : a ∈ active G v :=
    mem_filter.mpr ⟨(mem_inter.mp hm).2,M,(mem_inter.mp hm).1⟩
  have mem (i) (hi : i ∈ active G v) : i ∈ M.val ↔ i = a := by
    have hi' := (mem_filter.mp hi).1
    have h : i ∈ M.val ∩ incident G v ↔ i = a := by rw [ha,mem_singleton]
    simpa [hi'] using h
  change (j ∈ M.val ↔ ¬k ∈ M.val)
  rw [mem j hj,mem k hk]
  rw [← hpair] at ht
  rcases mem_insert.mp ht with rfl | ht
  · simp [Ne.symm hne]
  obtain rfl := mem_singleton.mp ht
  simp [hne]

variable [Fintype V]

lemma uniform (hn : ∀ j ∈ near G, ¬Related G e j) {v : V}
    (hj : j ∈ active G v) (hr : Related G e j) :
    ∀ k ∈ active G v, Related G e k := by
  have h : v ∉ high G := fun hv => hn _ (mem_biUnion.mpr ⟨v,hv,hj⟩) hr
  have hc : (active G v).card ≤ 2 := by
    by_contra! hc
    exact h (mem_filter.mpr ⟨mem_univ _,hc⟩)
  intro k hk
  by_cases he : j = k
  · exact he ▸ hr
  exact related_next G hr (two_edges G hc hj hk he)

def mix (e : E) (M N : PM G) :=
  univ.filter fun j => if Related G e j then j ∈ N.val else j ∈ M.val

omit [Fintype V] in
@[simp] lemma mem_mix (M N : PM G) :
    j ∈ mix G e M N ↔ if Related G e j then j ∈ N.val else j ∈ M.val := by
  simp [mix]

lemma perfect_mix (hn : ∀ j ∈ near G, ¬Related G e j) (M N : PM G) :
    IsPerfect G (mix G e M N) := by
  intro v
  have hlocal : ∃ W : PM G, ∀ j ∈ active G v, (j ∈ mix G e M N ↔ j ∈ W.val) := by
    by_cases h : ∃ j ∈ active G v, Related G e j
    · obtain ⟨j,hj,hr⟩ := h
      exact ⟨N,fun k hk => by simp [uniform G hn hj hr k hk]⟩
    push Not at h
    exact ⟨M,fun k hk => by simp [h k hk]⟩
  obtain ⟨W,hw⟩ := hlocal
  have he : mix G e M N ∩ incident G v = W.val ∩ incident G v := by
    ext j
    rw [mem_inter,mem_inter]
    by_cases hi : j ∈ incident G v
    · by_cases hu : usable G j
      · rw [hw j (mem_filter.mpr ⟨hi,hu⟩)]
      have h (T : PM G) : j ∉ T.val := fun hj => hu ⟨T,hj⟩
      simp [h]
    simp [hi]
  rw [he]
  exact W.property v

lemma constant_or_related {D : Finset E} (hd : Determines G D) (hu : usable G e) :
    (∀ M : PM G, e ∈ M.val) ∨ ∃ j ∈ near G ∪ D, Related G e j := by
  by_cases h : ∃ j ∈ near G ∪ D, Related G e j
  · exact .inr h
  push Not at h
  obtain ⟨M,hm⟩ := hu
  left
  intro N
  let W : PM G := ⟨_,perfect_mix G (fun j hj => h j (mem_union_left D hj)) M N⟩
  have he : W = M := by
    apply hd
    intro j hj
    exact (mem_mix G M N).trans (by rw [ite_eq_right (h j (mem_union_right _ hj))])
  have hr : Related G e e := .inl fun _ => Iff.rfl
  have hw : e ∈ W.val := he.symm ▸ hm
  change e ∈ mix G e M N at hw
  simpa [hr] using hw

end LogRank.MatchingCover.Compression
