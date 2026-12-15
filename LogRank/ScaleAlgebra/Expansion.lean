module

public import LogRank.ScaleAlgebra.Assembly

/-!
# Splitting and expanding the matrix weights at a cut
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A W : Type} [Fintype A] [DecidableEq A] {E L U S : Finset A} {p q r : Blocks A}

lemma joined_mem (h : Division E L U) (hp : p ∈ parts L) (hq : q ∈ parts U) :
    p ∪ q ∈ parts E := by
  obtain ⟨hp,ep⟩ := mem_parts.mp hp
  obtain ⟨hq,eq⟩ := mem_parts.mp hq
  exact mem_parts.mpr ⟨hp.join hq (by rw [ep,eq]; exact h.disj),
    by rw [covered_union,ep,eq,h.join]⟩

lemma inside_join (h : Division E L U) (hp : p ∈ parts L) (hq : q ∈ parts U) :
    inside L (p ∪ q) = p := by
  obtain ⟨_,ep⟩ := mem_parts.mp hp
  obtain ⟨hq,eq⟩ := mem_parts.mp hq
  ext C
  rw [inside,mem_filter,mem_union]
  constructor
  · rintro ⟨hc|hc,hl⟩
    · exact hc
    obtain ⟨x,hx⟩ := hq.nonempty _ hc
    have hu : C ⊆ U := by rw [← eq]; exact subset_covered hc
    exact (Finset.disjoint_left.mp h.disj (hl hx) (hu hx)).elim
  exact fun hc => ⟨.inl hc,by rw [← ep]; exact subset_covered hc⟩

private lemma joined_inj (h : Division E L U) :
    Set.InjOn (fun z : Blocks A × Blocks A => z.1 ∪ z.2)
      (↑(parts L ×ˢ parts U) : Set (Blocks A × Blocks A)) := by
  intro x hx y hy he
  obtain ⟨hx1,hx2⟩ := mem_product.mp hx
  obtain ⟨hy1,hy2⟩ := mem_product.mp hy
  change x.1 ∪ x.2 = y.1 ∪ y.2 at he
  apply Prod.ext
  · rw [← inside_join h hx1 hx2,← inside_join h hy1 hy2,he]
  rw [← inside_join h.symm hx2 hx1,← inside_join h.symm hy2 hy1,union_comm,
    he,union_comm]

lemma assemble_pair (n : ℕ) (D : Family A W) (h : Division E L U) :
    h.combine (assemble n D L) (assemble n D U) =
      ∑ p ∈ parts L, ∑ q ∈ parts U, weightedBlock n D E (p ∪ q) := by
  rw [assemble,assemble,Division.combine,kron_sum_left,pull_sum]
  simp only [kron_sum_right,pull_sum]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  exact (term_union n D h (mem_parts.mp hp).2 (mem_parts.mp hq).2 (mem_parts.mp hp).1).symm

/-- The terms respecting a division form a sub-sum of positive matrices. -/
lemma assemble_split [Fintype W] (n : ℕ) {D : Family A W} (d : Admissible D)
    (h : Division E L U) :
    Dom (h.combine (assemble n D L) (assemble n D U)) (assemble n D E) := by
  rw [assemble_pair n D h,← sum_product' (f := fun p q => weightedBlock n D E (p ∪ q)),
    ← sum_image (f := weightedBlock n D E) (joined_inj h),assemble]
  intro v
  rw [quad_sum,quad_sum]
  refine sum_le_sum_of_subset_of_nonneg ?_
    (fun _ hp _ => quad_nonneg (term_pd n d hp).posSemidef v)
  intro r hr
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
  exact joined_mem h (mem_product.mp hz).1 (mem_product.mp hz).2

/-- The product of the two free partition sums outside a crossing family. -/
def outsideSum (n : ℕ) (D : Family A W) (S L : Finset A) : Mat (Words W Lᶜ) :=
  (Division.outside L S).combine (assemble n D (S \ L)) (assemble n D (Sᶜ \ L))

def sideTerm (n : ℕ) (D : Family A W) (S : Finset A) (p : Blocks A) : Mat (A → W) :=
  pull (cutWords W (covered p))
    (weightedBlock n D (covered p) p ⊗ₖ outsideSum n D S (covered p))

def uncrossed (n : ℕ) (D : Family A W) (S : Finset A) : Mat (A → W) :=
  pull (cutWords W S) (assemble n D S ⊗ₖ assemble n D Sᶜ)

lemma sideTerm_eq (n : ℕ) (D : Family A W) (hp : p ∈ crossings S) :
    sideTerm n D S p =
      ∑ q ∈ parts (S \ covered p), ∑ r ∈ parts (Sᶜ \ covered p),
        pull (allWords A W) (weightedBlock n D univ (p ∪ (q ∪ r))) := by
  unfold sideTerm outsideSum
  rw [assemble_pair]
  simp only [kron_sum_right,pull_sum]
  refine sum_congr rfl fun q hq => sum_congr rfl fun r hr => ?_
  have hh := joined_mem (Division.outside (covered p) S) hq hr
  rw [term_union n D (Division.all (covered p)) rfl (mem_parts.mp hh).2
    (mem_crossings.mp hp).1,Division.combine,pull_comp,all_cut]

theorem whole_expansion (n : ℕ) (D : Family A W) (S : Finset A) :
    whole n D = ∑ p ∈ crossings S, sideTerm n D S p := by
  rw [whole,assemble,pull_sum,sum_splitting S]
  exact sum_congr rfl fun _ hp => (sideTerm_eq n D hp).symm

lemma sideTerm_empty (n : ℕ) (D : Family A W) (S : Finset A) :
    sideTerm n D S ∅ = uncrossed n D S := by
  rw [sideTerm_eq n D (empty_crossings S),covered_empty,sdiff_empty,sdiff_empty,
    uncrossed,← all_cut,← pull_comp,← Division.combine,assemble_pair]
  simp only [pull_sum,empty_union]

lemma uncrossed_dom [Fintype W] (n : ℕ) {D : Family A W} (d : Admissible D) (S : Finset A) :
    Dom (uncrossed n D S) (whole n D) := by
  rw [uncrossed,← all_cut,← pull_comp,whole]
  exact dom_pull _ (assemble_split n d (Division.all S))

end LogRank.ScaleAlgebra
