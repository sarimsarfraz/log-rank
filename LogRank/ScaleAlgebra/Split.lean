module

public import LogRank.ScaleAlgebra.Partition

/-!
# Splitting a set partition into crossing and confined blocks
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A : Type} [Fintype A] [DecidableEq A]
  {p q r : Blocks A} {C S : Finset A}

/-- A block crossing the cut meets both parts. -/
def Mixed (S C : Finset A) : Prop := (C ∩ S).Nonempty ∧ (C ∩ Sᶜ).Nonempty

lemma Mixed.compl (h : Mixed S C) : Mixed Sᶜ C := by
  rw [Mixed,compl_compl]
  exact h.symm

lemma Mixed.outside (h : Mixed S C) : ¬ C ⊆ S := by
  obtain ⟨i,hi⟩ := h.2
  exact fun hs => mem_compl.mp (mem_inter.mp hi).2 (hs (mem_inter.mp hi).1)

lemma mixed_or (S C : Finset A) : Mixed S C ∨ C ⊆ S ∨ C ⊆ Sᶜ := by
  by_cases hl : C ⊆ S
  · exact .inr (.inl hl)
  by_cases hr : C ⊆ Sᶜ
  · exact .inr (.inr hr)
  simp only [Finset.subset_iff,not_forall,exists_prop,mem_compl,not_not] at hl hr
  obtain ⟨i,hi,hni⟩ := hl
  obtain ⟨j,hj,hnj⟩ := hr
  exact .inl ⟨⟨j,mem_inter.mpr ⟨hj,hnj⟩⟩,⟨i,mem_inter.mpr ⟨hi,mem_compl.mpr hni⟩⟩⟩

/-- Partial partitions consisting only of crossing blocks. -/
def crossings (S : Finset A) : Finset (Blocks A) :=
  univ.filter fun p => Packing p ∧ ∀ C ∈ p, Mixed S C

@[simp] lemma mem_crossings :
    p ∈ crossings S ↔ Packing p ∧ ∀ C ∈ p, Mixed S C := by simp [crossings]

lemma empty_crossings (S : Finset A) : ∅ ∈ crossings S :=
  mem_crossings.mpr ⟨packing_empty,by simp⟩

lemma crossings_compl (h : p ∈ crossings S) : p ∈ crossings Sᶜ :=
  mem_crossings.mpr ⟨(mem_crossings.mp h).1,fun C hc => ((mem_crossings.mp h).2 C hc).compl⟩

omit [Fintype A] in
def inside (S : Finset A) (p : Blocks A) : Blocks A := p.filter (· ⊆ S)

def mixedBlocks (S : Finset A) (p : Blocks A) : Blocks A := p.filter (Mixed S)

lemma mixedBlocks_mem (S : Finset A) (hp : Packing p) : mixedBlocks S p ∈ crossings S :=
  mem_crossings.mpr ⟨hp.sub (filter_subset _ _),fun _ hc => (mem_filter.mp hc).2⟩

lemma mixedBlocks_compl (S : Finset A) (p : Blocks A) :
    mixedBlocks Sᶜ p = mixedBlocks S p := by
  ext C
  simp only [mixedBlocks,mem_filter,Mixed,compl_compl]
  tauto

lemma split_family (S : Finset A) (p : Blocks A) :
    mixedBlocks S p ∪ (inside S p ∪ inside Sᶜ p) = p := by
  ext C
  simp only [mem_union,mixedBlocks,inside,mem_filter]
  have := mixed_or S C
  tauto

lemma inside_mem (S : Finset A) (h : p ∈ parts univ) :
    inside S p ∈ parts (S \ covered (mixedBlocks S p)) := by
  obtain ⟨hp,he⟩ := mem_parts.mp h
  refine mem_parts.mpr ⟨hp.sub (filter_subset _ _),?_⟩
  have hd : Disjoint (inside S p) (mixedBlocks S p) := by
    exact Finset.disjoint_left.mpr fun _ hc ht =>
      (mem_filter.mp ht).2.outside (mem_filter.mp hc).2
  have hh := hp.separate (filter_subset (· ⊆ S) p) (filter_subset (Mixed S) p) hd
  ext i
  rw [mem_sdiff]
  constructor
  · intro hi
    refine ⟨?_,Finset.disjoint_left.mp hh hi⟩
    obtain ⟨C,hc,hic⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hc).2 hic
  · rintro ⟨hi,hn⟩
    obtain ⟨C,hc,hic⟩ := mem_biUnion.mp (show i ∈ covered p by rw [he]; simp)
    refine mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨hc,?_⟩,hic⟩
    rcases mixed_or S C with hm|hl|hr
    · exact (hn (subset_covered (show C ∈ mixedBlocks S p from mem_filter.mpr ⟨hc,hm⟩) hic)).elim
    · exact hl
    · exact (mem_compl.mp (hr hic) hi).elim

lemma inside_right_mem (S : Finset A) (h : p ∈ parts univ) :
    inside Sᶜ p ∈ parts (Sᶜ \ covered (mixedBlocks S p)) := by
  simpa only [mixedBlocks_compl] using inside_mem Sᶜ h

lemma rejoin_parts (hq : q ∈ parts (S \ covered p)) (hr : r ∈ parts (Sᶜ \ covered p)) :
    q ∪ r ∈ parts (univ \ covered p) := by
  obtain ⟨hq,eq⟩ := mem_parts.mp hq
  obtain ⟨hr,er⟩ := mem_parts.mp hr
  refine mem_parts.mpr ⟨hq.join hr ?_,?_⟩
  · rw [eq,er]
    exact Disjoint.mono sdiff_subset sdiff_subset disjoint_compl_right
  rw [covered_union,eq,er]
  ext i
  simp only [mem_sdiff,mem_union,mem_compl,mem_univ]
  tauto

lemma confined_subset (hq : q ∈ parts (S \ covered p)) (hc : C ∈ q) : C ⊆ S := by
  have h := subset_covered hc
  rw [(mem_parts.mp hq).2] at h
  exact h.trans sdiff_subset

lemma rejoin_mixed (hp : p ∈ crossings S)
    (hq : q ∈ parts (S \ covered p)) (hr : r ∈ parts (Sᶜ \ covered p)) :
    mixedBlocks S (p ∪ (q ∪ r)) = p := by
  ext C
  rw [mixedBlocks,mem_filter,mem_union,mem_union]
  constructor
  · rintro ⟨hc|hc|hc,hm⟩
    · exact hc
    · exact (hm.outside (confined_subset hq hc)).elim
    · exact (hm.compl.outside (confined_subset hr hc)).elim
  exact fun hc => ⟨.inl hc,(mem_crossings.mp hp).2 C hc⟩

lemma rejoin_left (hp : p ∈ crossings S)
    (hq : q ∈ parts (S \ covered p)) (hr : r ∈ parts (Sᶜ \ covered p)) :
    inside S (p ∪ (q ∪ r)) = q := by
  ext C
  rw [inside,mem_filter,mem_union,mem_union]
  constructor
  · rintro ⟨hc|hc|hc,hs⟩
    · exact ((mem_crossings.mp hp).2 C hc).outside hs |>.elim
    · exact hc
    · obtain ⟨i,hi⟩ := (mem_parts.mp hr).1.nonempty C hc
      exact (mem_compl.mp (confined_subset hr hc hi) (hs hi)).elim
  exact fun hc => ⟨.inr (.inl hc),confined_subset hq hc⟩

lemma rejoin_right (hp : p ∈ crossings S)
    (hq : q ∈ parts (S \ covered p)) (hr : r ∈ parts (Sᶜ \ covered p)) :
    inside Sᶜ (p ∪ (q ∪ r)) = r := by
  rw [union_comm q]
  exact rejoin_left (crossings_compl hp) hr (by simpa only [compl_compl])

lemma sum_mixed {M : Type} [AddCommMonoid M] (hp : p ∈ crossings S) (f : Blocks A → M) :
    ∑ u ∈ parts univ with mixedBlocks S u = p, f u =
      ∑ q ∈ parts (S \ covered p), ∑ r ∈ parts (Sᶜ \ covered p), f (p ∪ (q ∪ r)) := by
  rw [← sum_product' (f := fun q r => f (p ∪ (q ∪ r)))]
  refine sum_bij' (fun u _ => (inside S u,inside Sᶜ u))
    (fun z _ => p ∪ (z.1 ∪ z.2)) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hu',rfl⟩ := mem_filter.mp hu
    exact mem_product.mpr ⟨inside_mem S hu',inside_right_mem S hu'⟩
  · intro z hz
    obtain ⟨hq,hr⟩ := mem_product.mp hz
    exact mem_filter.mpr ⟨remaining_join (mem_crossings.mp hp).1
      (subset_univ _) (rejoin_parts hq hr),rejoin_mixed hp hq hr⟩
  · intro u hu
    rw [← (mem_filter.mp hu).2,split_family]
  · intro z hz
    obtain ⟨hq,hr⟩ := mem_product.mp hz
    exact Prod.ext (rejoin_left hp hq hr) (rejoin_right hp hq hr)
  · intro u hu
    rw [← (mem_filter.mp hu).2,split_family]

/-- Group the sum by the crossing blocks, leaving the two unconstrained
partition sums inside. -/
theorem sum_splitting {M : Type} [AddCommMonoid M] (S : Finset A) (f : Blocks A → M) :
    ∑ u ∈ parts univ, f u = ∑ p ∈ crossings S,
      ∑ q ∈ parts (S \ covered p), ∑ r ∈ parts (Sᶜ \ covered p), f (p ∪ (q ∪ r)) := by
  rw [← sum_fiberwise_of_maps_to (g := mixedBlocks S)
    (fun p hp => mixedBlocks_mem S (mem_parts.mp hp).1) f]
  exact sum_congr rfl fun _ hp => sum_mixed hp f

/-- Trace of each crossing block on one part of the cut. -/
def sliced (S : Finset A) (p : Blocks A) := p.image (· ∩ S)

lemma sliced_inj (hp : p ∈ crossings S) : Set.InjOn (fun C => C ∩ S) (↑p : Set (Finset A)) := by
  intro C hc D hd he
  obtain ⟨i,hi⟩ := ((mem_crossings.mp hp).2 C hc).1
  change C ∩ S = D ∩ S at he
  have hi' : i ∈ D ∩ S := he ▸ hi
  by_contra hn
  exact Finset.disjoint_left.mp ((mem_crossings.mp hp).1.disjoint _ hc _ hd hn)
    (mem_inter.mp hi).1 (mem_inter.mp hi').1

omit [Fintype A] in
lemma covered_sliced (S : Finset A) (p : Blocks A) :
    covered (sliced S p) = covered p ∩ S := by
  ext i
  simp only [covered,sliced,mem_biUnion,mem_image,id_eq,mem_inter]
  constructor
  · rintro ⟨_,⟨C,hc,rfl⟩,hi⟩
    exact ⟨⟨C,hc,(mem_inter.mp hi).1⟩,(mem_inter.mp hi).2⟩
  rintro ⟨⟨C,hc,hi⟩,hs⟩
  exact ⟨_,⟨C,hc,rfl⟩,mem_inter.mpr ⟨hi,hs⟩⟩

lemma packing_sliced (hp : p ∈ crossings S) : Packing (sliced S p) := by
  constructor
  · intro _ hc
    obtain ⟨C,hcp,rfl⟩ := mem_image.mp hc
    exact ((mem_crossings.mp hp).2 C hcp).1
  intro _ hc _ hd hn
  obtain ⟨C,hcp,rfl⟩ := mem_image.mp hc
  obtain ⟨D,hdp,rfl⟩ := mem_image.mp hd
  exact Disjoint.mono inter_subset_left inter_subset_left
    ((mem_crossings.mp hp).1.disjoint _ hcp _ hdp (fun h => hn (by rw [h])))

lemma sliced_card (hp : p ∈ crossings S) : (sliced S p).card = p.card :=
  card_image_of_injOn (sliced_inj hp)

lemma within_parts (hp : p ∈ crossings S) (hq : q ∈ parts (S \ covered p)) :
    sliced S p ∪ q ∈ parts S := by
  have h : covered (sliced S p) ⊆ S := (covered_sliced S p) ▸ inter_subset_right
  apply remaining_join (packing_sliced hp) h
  rwa [covered_sliced,show S \ (covered p ∩ S) = S \ covered p by
    ext; simp]

end LogRank.ScaleAlgebra
