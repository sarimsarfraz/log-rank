module
public import LogRank.MixedAnd.Catalog

/-!
# Coalescing equal supports

The same construction handles duplicate labels at the root and
the terms that become equal after setting a whole batch to one.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd
open Finset MixedSampling Fractional
open scoped Classical

variable {I X Y A J : Type} [DecidableEq I]

section Collect
variable (K : Finset J) (T : J → Finset I) (H : J → Matrix X Y ℝ)

def supports := (K.image T).filter Finset.Nonempty

def collect (s : Finset I) := ∑ j ∈ K with T j = s, H j

lemma collect_eval (x : X) (y : Y) (W : Finset I) :
    (∑ j ∈ K with T j ⊆ W, H j x y) =
      (∑ j ∈ K with T j ⊆ ∅, H j x y) +
        ∑ s ∈ supports K T with s ⊆ W, collect K T H s x y := by
  simp only [collect,Matrix.sum_apply]
  rw [sum_fiberwise_eq_sum_filter K _ T (fun j => H j x y)]
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hi := mem_image_of_mem T hj
  by_cases he : T j = ∅
  · simp [he,supports]
  have hn := Finset.nonempty_iff_ne_empty.mpr he
  simp [supports,hi,he,hn]

lemma collect_rank (P : X → Finset I) (Q : Y → Finset I)
    (U : Finset X) (V : Finset Y) (D : Finset I) :
    (∑ s ∈ supports K T with D ⊆ s, weight P Q U V s (collect K T H s)) ≤
    ∑ j ∈ K with (T j).Nonempty ∧ D ⊆ T j, weight P Q U V (T j) (H j) := by
  calc
    _ ≤ ∑ s ∈ supports K T with D ⊆ s,
        ∑ j ∈ K with T j = s, weight P Q U V (T j) (H j) := by
      refine sum_le_sum fun s _ => (rank_sum H _ _ _).trans ?_
      apply sum_le_sum
      intro j hj
      rw [(mem_filter.mp hj).2]
      exact le_rfl
    _ ≤ _ := by
      rw [sum_fiberwise_eq_sum_filter]
      refine sum_le_sum_of_subset fun j hj => ?_
      obtain ⟨hj,hs⟩ := mem_filter.mp hj
      obtain ⟨hs,hd⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨hj,(mem_filter.mp hs).2,hd⟩

end Collect

namespace Node
variable {G : Game I X Y A} (N : Node G)

lemma initial [Fintype X] [Fintype Y] (H : A → Matrix X Y ℝ)
    (he : ∀ Z x y, Z ⊆ G.P x → Z ⊆ G.Q y →
      sign (G.F Z x y) = ∑ a ∈ G.K with G.T a ⊆ Z, H a x y) :
    ∃ B : Node G, B.U = univ ∧ B.V = univ ∧ B.Z = ∅ ∧
      B.L ≤ ∑ a ∈ G.K with (G.T a).Nonempty,
        weight G.P G.Q univ univ (G.T a) (H a) := by
  let B : Node G :=
    { U := univ
      V := univ
      Z := ∅
      S := supports G.K G.T
      H := collect G.K G.T H
      knownL := fun _ _ => empty_subset _
      knownR := fun _ _ => empty_subset _
      card := (card_filter_le ..).trans card_image_le
      positive := fun _ hs => (mem_filter.mp hs).2
      label := by
        intro s hs
        obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_filter.mp hs).1
        exact ⟨a,ha,Subset.rfl⟩
      eval := by
        intro x _ y _ W hp hq
        rw [empty_union,he _ x y hp hq,he _ x y (empty_subset _) (empty_subset _)]
        exact collect_eval _ _ _ _ _ _ }
  refine ⟨B,rfl,rfl,rfl,?_⟩
  rw [← freq_empty]
  simpa [B,freq,w] using collect_rank G.K G.T H G.P G.Q univ univ ∅

lemma subset_shift (s W D : Finset I) : s ⊆ W ∪ D ↔ s \ W ⊆ D := by
  constructor
  · intro h i hi
    obtain ⟨hi,hW⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (h hi)).resolve_left hW
  intro h i hi
  by_cases hw : i ∈ W
  · exact mem_union_left _ hw
  exact mem_union_right _ (h (mem_sdiff.mpr ⟨hi,hw⟩))

def shift (W : Finset I) : Node G where
  U := active G.P N.U W
  V := active G.Q N.V W
  Z := N.Z ∪ W
  S := supports N.S (fun s => s \ W)
  H := collect N.S (fun s => s \ W) N.H
  knownL := fun x hx => union_subset (N.knownL x (mem_active.mp hx).1) (mem_active.mp hx).2
  knownR := fun y hy => union_subset (N.knownR y (mem_active.mp hy).1) (mem_active.mp hy).2
  card := (card_filter_le ..).trans (card_image_le.trans N.card)
  positive := fun _ hs => (mem_filter.mp hs).2
  label := by
    intro s hs
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp hs).1
    obtain ⟨a,ha,hu⟩ := N.label u hu
    exact ⟨a,ha,sdiff_subset.trans hu⟩
  eval := by
    intro x hx y hy D hp hq
    obtain ⟨hx,hW⟩ := mem_active.mp hx
    obtain ⟨hy,hW'⟩ := mem_active.mp hy
    rw [union_assoc,N.eval x hx y hy _ (union_subset hW hp) (union_subset hW' hq),
      N.eval x hx y hy _ hW hW',add_assoc]
    congr 1
    have h : ∀ s : Finset I, (s ⊆ W) ↔ s \ W ⊆ ∅ :=
      fun s => by simpa only [union_empty] using subset_shift s W ∅
    simp_rw [subset_shift _ W D,h]
    exact collect_eval _ _ _ _ _ _

lemma shift_freq (W D : Finset I) : (N.shift W).freq D ≤ N.freq D := by
  refine (collect_rank N.S (fun s => s \ W) N.H G.P G.Q
    (active G.P N.U W) (active G.Q N.V W) D).trans ?_
  refine le_trans (b := ∑ s ∈ N.S with (s \ W).Nonempty ∧ D ⊆ s \ W,
    N.w N.U N.V s) ?_ ?_
  · exact sum_le_sum fun s _ => rankOn_mono _ (active_sdiff ..) (active_sdiff ..)
  refine sum_le_sum_of_subset fun s hs => ?_
  obtain ⟨hs,_,hd⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨hs,hd.trans sdiff_subset⟩

lemma shift_le (W : Finset I) : (N.shift W).L ≤ N.L := by
  simpa only [freq_empty] using N.shift_freq W ∅

lemma lift_difference {W D : Finset I} {k : ℕ}
    (h : Difference (N.shift W).S k D) :
    ∃ K ∈ catalog N.S k, D = K \ W := by
  obtain ⟨s,hs,A,hA,hk,rfl,_⟩ := h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp hs).1
  have hi : A ⊆ N.S.image (fun s => s \ W) := hA.trans (filter_subset ..)
  obtain ⟨F,hF,rfl,hc⟩ := small_preimage hi
  refine ⟨u \ F.biUnion id,mem_image.mpr ⟨(u,F.toList),
    mem_product.mpr ⟨hu,mem_words (fun _ ht => hF (mem_toList.mp ht))
      (by simpa using hc.trans hk)⟩,by simp⟩,?_⟩
  ext i
  by_cases hw : i ∈ W <;> simp [image_biUnion,hw]

end Node
end LogRank.MixedAnd
