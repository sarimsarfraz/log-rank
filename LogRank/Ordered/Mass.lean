module
public import LogRank.Ordered.Basic

/-! Exact counts of successful pairs and rectangular partitions. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {s : ℕ → X → Y → ℝ}

def mass (S : Finset X) (T : Finset Y) (P : X → Y → Prop) : ℕ :=
  ((S ×ˢ T).filter fun p => P p.1 p.2).card

variable {P Q : X → Y → Prop}

lemma mass_le (P : X → Y → Prop) (S : Finset X) (T : Finset Y) :
    mass S T P ≤ S.card*T.card := card_filter_le _ _ |>.trans (card_product _ _).le

lemma mass_all (S : Finset X) (T : Finset Y) :
    mass S T (fun _ _ => True) = S.card*T.card := by simp [mass]

lemma mass_mono (h : ∀ x ∈ S, ∀ y ∈ T, P x y → Q x y) :
    mass S T P ≤ mass S T Q := by
  apply card_le_card
  intro p hp
  obtain ⟨hxy,he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hxy,h _ (mem_product.mp hxy).1 _ (mem_product.mp hxy).2 he⟩

lemma mass_or (P Q : X → Y → Prop) (S : Finset X) (T : Finset Y) :
    mass S T (fun x y => P x y ∨ Q x y) ≤ mass S T P + mass S T Q := by
  unfold mass
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro z hz
  simp only [mem_filter] at hz
  obtain ⟨hm,he|he⟩ := hz
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hm,he⟩))
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hm,he⟩))

lemma mass_cover {ι : Type} (I : Finset ι) (E : ι → X → Y → Prop)
    (h : ∀ x ∈ S, ∀ y ∈ T, P x y → ∃ i ∈ I, E i x y) :
    mass S T P ≤ ∑ i ∈ I, mass S T (E i) := by
  unfold mass
  refine le_trans (card_le_card ?_) card_biUnion_le
  intro p hp
  obtain ⟨hxy,he⟩ := mem_filter.mp hp
  obtain ⟨i,hi,hp⟩ := h _ (mem_product.mp hxy).1 _ (mem_product.mp hxy).2 he
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hxy,hp⟩⟩

lemma mass_rows (S : Finset X) (T : Finset Y) (P : X → Y → Prop) :
    mass S T P = ∑ x ∈ S, (T.filter (P x)).card := by
  simp only [mass,card_filter,sum_product]

lemma mass_cols (S : Finset X) (T : Finset Y) (P : X → Y → Prop) :
    mass S T P = ∑ y ∈ T, (S.filter fun x => P x y).card := by
  simp only [mass,card_filter,sum_product]
  exact sum_comm

lemma mass_split_left (S : Finset X) (T : Finset Y) (P : X → Y → Prop) (p : X → Prop) [DecidablePred p] :
    mass (S.filter p) T P + mass (S.filter fun x => ¬p x) T P = mass S T P := by
  simp only [mass_rows]
  exact sum_filter_add_sum_filter_not _ _ _

lemma mass_split_right (S : Finset X) (T : Finset Y) (P : X → Y → Prop) (p : Y → Prop) [DecidablePred p] :
    mass S (T.filter p) P + mass S (T.filter fun y => ¬p y) P = mass S T P := by
  simp only [mass_cols]
  exact sum_filter_add_sum_filter_not _ _ _

lemma mass_decomp (P : X → Y → Prop) (hu : U ⊆ S) (hv : V ⊆ T) :
    mass U V P + mass U (T \ V) P + mass (S \ U) T P = mass S T P := by
  have hs := mass_split_left S T P (· ∈ U)
  have ht := mass_split_right U T P (· ∈ V)
  rw [filter_mem_eq_inter,inter_eq_right.mpr hu,← sdiff_eq_filter] at hs
  rw [filter_mem_eq_inter,inter_eq_right.mpr hv,← sdiff_eq_filter] at ht
  rw [ht,hs]

end LogRank.Ordered
