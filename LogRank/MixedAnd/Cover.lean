module
public import LogRank.MixedAnd.Core

/-!
# A small public cover for a batch of probes

Count the incidences with the old, weighted monomials. At every
step some monomial covers more than a 1/C fraction of the remaining
probes. We use integer arithmetic to halve the count every C steps.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd
open Finset MixedSampling
open scoped Classical

variable {I X Y A : Type} [DecidableEq I] {K : Finset A} {T : A → Finset I}
  {Z W : Finset I} {b k : ℕ}

lemma Covered.empty : Covered K T ∅ b :=
  ⟨∅,empty_subset _,by simp,empty_subset _⟩

lemma Covered.mono (h : Covered K T Z b) (hk : b ≤ k) : Covered K T Z k := by
  obtain ⟨U,hu,hc,hz⟩ := h
  exact ⟨U,hu,hc.trans hk,hz⟩

lemma Covered.sub (h : Covered K T Z b) (hw : W ⊆ Z) : Covered K T W b := by
  obtain ⟨U,hu,hc,hz⟩ := h
  exact ⟨U,hu,hc,hw.trans hz⟩

lemma Covered.one (h : ∃ a ∈ K, Z ⊆ T a) : Covered K T Z 1 := by
  obtain ⟨a,ha,hz⟩ := h
  exact ⟨{a},singleton_subset_iff.mpr ha,by simp,by simpa⟩

lemma Covered.join (h : Covered K T Z b) (hw : Covered K T W k) :
    Covered K T (Z ∪ W) (b+k) := by
  obtain ⟨U,hu,hc,hz⟩ := h
  obtain ⟨V,hv,hd,hw⟩ := hw
  refine ⟨U ∪ V,union_subset hu hv,(card_union_le ..).trans (Nat.add_le_add hc hd),?_⟩
  rw [union_biUnion]
  exact union_subset_union hz hw

namespace Node
variable {G : Game I X Y A} (N : Node G) {C : ℕ} {D : Finset (Finset I)}

lemma greedy (hD : D.Nonempty) (h : ∀ u ∈ D, N.L < C * N.freq u) :
    ∃ s ∈ N.S, D.card < C * (D.filter fun u => u ⊆ s).card := by
  by_contra! hm
  have hlt : D.card * N.L < ∑ u ∈ D, C * N.freq u := by
    simpa only [sum_const,smul_eq_mul] using sum_lt_sum_of_nonempty hD h
  apply not_le.mpr hlt
  unfold L mass freq
  rw [← mul_sum]
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [← sum_filter,sum_const,smul_eq_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (hm s hs)

private lemma shrink {n : ℕ} (hn : 0 < n) (k : ℕ) (h : ∀ u ∈ D, N.L < C * N.freq u)
    (hc : C * D.card < (C+k) * n) :
    ∃ E ⊆ D, E.card < n ∧ ∃ Z, Covered G.K G.T Z k ∧ D.biUnion id ⊆ Z ∪ E.biUnion id := by
  induction k generalizing D with
  | zero =>
    rw [add_zero] at hc
    exact ⟨D,Subset.rfl,Nat.lt_of_mul_lt_mul_left hc,∅,.empty,subset_union_right⟩
  | succ k ih =>
    by_cases hsmall : D.card < n
    · exact ⟨D,Subset.rfl,hsmall,∅,.empty,subset_union_right⟩
    have hlarge := le_of_not_gt hsmall
    obtain ⟨s,hs,hs'⟩ := N.greedy (card_pos.mp (hn.trans_le hlarge)) h
    let F := D.filter fun u => ¬ u ⊆ s
    have hF : F ⊆ D := filter_subset ..
    have hc' : C * F.card < (C+k) * n := by
      have he : (D.filter fun u => u ⊆ s).card + F.card = D.card :=
        card_filter_add_card_filter_not _
      rw [← he,mul_add,← add_assoc,add_mul (C+k),one_mul] at hc
      omega
    obtain ⟨E,hE,hN,Z,hZ,hU⟩ := ih (fun u hu => h u (hF hu)) hc'
    refine ⟨E,hE.trans hF,hN,Z ∪ s,hZ.join (.one (N.label s hs)),?_⟩
    apply biUnion_subset_iff_forall_subset.mpr
    intro u hu
    by_cases hus : u ⊆ s
    · exact hus.trans (subset_union_right.trans subset_union_left)
    have huf : u ∈ F := mem_filter.mpr ⟨hu,hus⟩
    exact ((subset_biUnion_of_mem id huf).trans hU).trans
      (union_subset_union subset_union_left Subset.rfl)

lemma cover_batch (h : ∀ u ∈ D, N.L < C * N.freq u) (hC : 0 < C)
    (hc : D.card < 2^b) : Covered G.K G.T (D.biUnion id) (C*b) := by
  induction b generalizing D with
  | zero =>
    have : D = ∅ := card_eq_zero.mp (by simpa using hc)
    rw [this,biUnion_empty]
    exact .empty
  | succ b ih =>
    have hp : C * D.card < (C+C) * 2^b := by
      rw [← two_mul,mul_comm 2 C,mul_assoc,← pow_succ']
      exact (Nat.mul_lt_mul_left hC).mpr hc
    obtain ⟨E,hE,hN,Z,hZ,hU⟩ := N.shrink (by positivity) C h hp
    rw [Nat.mul_succ,add_comm]
    exact (hZ.join (ih (fun u hu => h u (hE hu)) hN)).sub hU

end Node
end LogRank.MixedAnd
