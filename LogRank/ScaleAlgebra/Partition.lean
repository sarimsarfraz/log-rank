module

public import LogRank.ScaleAlgebra.Slots

/-!
# Families of disjoint nonempty subsets of tensor slots
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

abbrev Blocks (A : Type) := Finset (Finset A)

variable {A : Type} {p q r : Blocks A} {C D S T : Finset A}

/-- A partial partition. Its union need not be the whole set of slots. -/
structure Packing (p : Blocks A) : Prop where
  nonempty : ∀ C ∈ p, C.Nonempty
  disjoint : ∀ C ∈ p, ∀ D ∈ p, C ≠ D → Disjoint C D

lemma packing_empty : Packing (∅ : Blocks A) := by
  constructor <;> simp

lemma packing_single (h : C.Nonempty) : Packing {C} := by
  constructor <;> simp [h]

lemma Packing.sub (h : Packing p) (h' : q ⊆ p) : Packing q :=
  ⟨fun _ hc => h.nonempty _ (h' hc),fun _ hc _ hd => h.disjoint _ (h' hc) _ (h' hd)⟩

variable [DecidableEq A]

/-- The set covered by a partial partition. -/
def covered (p : Blocks A) := p.biUnion id

@[simp] lemma covered_empty : covered (∅ : Blocks A) = ∅ := by simp [covered]
@[simp] lemma covered_single (C : Finset A) : covered {C} = C := by simp [covered]

lemma covered_union (p q : Blocks A) : covered (p ∪ q) = covered p ∪ covered q :=
  union_biUnion

lemma covered_insert (p : Blocks A) (C : Finset A) :
    covered (insert C p) = C ∪ covered p := biUnion_insert

lemma subset_covered (h : C ∈ p) : C ⊆ covered p :=
  fun _ hx => mem_biUnion.mpr ⟨C,h,hx⟩

lemma covered_mono (h : p ⊆ q) : covered p ⊆ covered q := by
  rw [covered,biUnion_subset_iff_forall_subset]
  exact fun C hc => subset_covered (h hc)

omit [DecidableEq A] in
lemma Packing.ne_empty (h : Packing p) (hc : C ∈ p) : C ≠ ∅ :=
  (h.nonempty _ hc).ne_empty

lemma Packing.empty_iff (h : Packing p) : covered p = ∅ ↔ p = ∅ := by
  refine ⟨fun he => eq_empty_iff_forall_notMem.mpr fun C hc => ?_,by rintro rfl; simp⟩
  obtain ⟨x,hx⟩ := h.nonempty C hc
  have ht := subset_covered hc hx
  rw [he] at ht
  exact notMem_empty _ ht

lemma Packing.card (h : Packing p) : (covered p).card = ∑ C ∈ p, C.card := by
  apply card_biUnion (t := id)
  exact fun C hc D hd => h.disjoint C hc D hd

lemma packing_disjoint (h : Packing p) (h' : Disjoint (covered p) (covered q)) :
    Disjoint p q := by
  rw [Finset.disjoint_left]
  intro C hp hq
  obtain ⟨x,hx⟩ := h.nonempty C hp
  exact Finset.disjoint_left.mp h' (subset_covered hp hx) (subset_covered hq hx)

lemma Packing.separate (h : Packing p) (hq : q ⊆ p) (hr : r ⊆ p) (hd : Disjoint q r) :
    Disjoint (covered q) (covered r) := by
  rw [covered,covered,disjoint_biUnion_left]
  intro C hc
  rw [disjoint_biUnion_right]
  exact fun D hD => h.disjoint _ (hq hc) _ (hr hD)
    (Finset.disjoint_iff_ne.mp hd C hc D hD)

lemma Packing.join (hp : Packing p) (hq : Packing q) (h : Disjoint (covered p) (covered q)) :
    Packing (p ∪ q) := by
  constructor
  · intro C hc
    exact (mem_union.mp hc).elim (hp.nonempty C) (hq.nonempty C)
  intro C hc D hd hn
  rcases mem_union.mp hc with hc|hc <;> rcases mem_union.mp hd with hd|hd
  · exact hp.disjoint _ hc _ hd hn
  · exact Disjoint.mono (subset_covered hc) (subset_covered hd) h
  · exact Disjoint.mono (subset_covered hc) (subset_covered hd) h.symm
  · exact hq.disjoint _ hc _ hd hn

lemma Packing.diff (hp : Packing p) (h : q ⊆ p) :
    covered (p \ q) = covered p \ covered q := by
  have hd : Disjoint q (p \ q) := Finset.disjoint_left.mpr fun _ hq ht => (mem_sdiff.mp ht).2 hq
  have hs := hp.separate h sdiff_subset hd
  rw [← union_sdiff_cancel_left hs,← covered_union,union_sdiff_of_subset h]

lemma Packing.insert_iff {C : Finset A} (h : C ∉ p) :
    Packing (insert C p) ↔ C.Nonempty ∧ Packing p ∧ Disjoint C (covered p) := by
  constructor
  · intro hp
    have hd : Disjoint ({C} : Blocks A) p := by simp [h]
    have ht := hp.separate (singleton_subset_iff.mpr (mem_insert_self _ _))
      (subset_insert _ _) hd
    rw [covered_single] at ht
    exact ⟨hp.nonempty C (mem_insert_self _ _),hp.sub (subset_insert _ _),ht⟩
  rintro ⟨hc,hp,hd⟩
  simpa only [singleton_union] using (packing_single hc).join hp (by simpa)

variable [Fintype A]

/-- The finite set of all set partitions of `S`. -/
def parts (S : Finset A) : Finset (Blocks A) :=
  univ.filter (fun p => Packing p ∧ covered p = S)

@[simp] lemma mem_parts : p ∈ parts S ↔ Packing p ∧ covered p = S := by simp [parts]

lemma parts_empty : parts (∅ : Finset A) = {∅} := by
  ext p
  rw [mem_parts,mem_singleton]
  refine ⟨fun h => h.1.empty_iff.mp h.2,?_⟩
  rintro rfl
  exact ⟨packing_empty,covered_empty⟩

lemma remaining_disjoint (h : q ∈ parts (S \ covered p)) :
    Disjoint (covered p) (covered q) := by
  rw [(mem_parts.mp h).2]
  exact Finset.disjoint_left.mpr fun _ hp ht => (mem_sdiff.mp ht).2 hp

lemma remaining_join (hp : Packing p) (hs : covered p ⊆ S)
    (hq : q ∈ parts (S \ covered p)) : p ∪ q ∈ parts S := by
  refine mem_parts.mpr ⟨hp.join (mem_parts.mp hq).1 (remaining_disjoint hq),?_⟩
  rw [covered_union,(mem_parts.mp hq).2,union_sdiff_of_subset hs]

lemma sum_containing {M : Type} [AddCommMonoid M] (hp : Packing p) (hs : covered p ⊆ S)
    (f : Blocks A → M) :
    ∑ r ∈ parts S with p ⊆ r, f r = ∑ q ∈ parts (S \ covered p), f (p ∪ q) := by
  refine sum_bij' (fun r _ => r \ p) (fun q _ => p ∪ q) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr,hp'⟩ := mem_filter.mp hr
    obtain ⟨h,e⟩ := mem_parts.mp hr
    exact mem_parts.mpr ⟨h.sub sdiff_subset,by rw [h.diff hp',e]⟩
  · intro q hq
    exact mem_filter.mpr ⟨remaining_join hp hs hq,subset_union_left⟩
  · exact fun _ hr => union_sdiff_of_subset (mem_filter.mp hr).2
  · exact fun _ hq => union_sdiff_cancel_left (packing_disjoint hp (remaining_disjoint hq))
  · intro r hr
    rw [union_sdiff_of_subset (mem_filter.mp hr).2]

end LogRank.ScaleAlgebra
