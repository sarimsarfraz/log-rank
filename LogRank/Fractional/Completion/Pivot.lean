module
public import LogRank.Fractional.Linear
public import LogRank.TwoThirds.Interpolation

/-!
# Completion at a maximal specified minor

On a partial matrix, choose a fully specified rectangle of maximum
rank. Shrink it to row and column bases. A row that sees the column
basis has fixed coefficients on that basis. Maximality ensures that
these same coefficients work at every specified entry whose column
sees the row basis.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Finset Matrix TwoThirds
open scoped Classical

variable {X Y : Type} {K : Type*} [Field K]
variable (M : Matrix X Y K) {A I : Finset X} {B J : Finset Y}

lemma rankOn_mono (hi : I ⊆ A) (hj : J ⊆ B) : rankOn M I J ≤ rankOn M A B :=
  (M.submatrix (fun x : A => x.val) (fun y : B => y.val)).rank_submatrix_le
    (fun x : I => ⟨x.val,hi x.property⟩) (fun y : J => ⟨y.val,hj y.property⟩)

lemma spans_of_rankOn (hi : I ⊆ A) (hr : rankOn M A B ≤ rankOn M I B) : Spans M A B I := by
  let N := M.submatrix (fun x : A => x.val) (fun y : B => y.val)
  let P := M.submatrix (fun i : I => i.val) (fun y : B => y.val)
  have hs : Submodule.span K (Set.range P.row) ≤ Submodule.span K (Set.range N.row) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨i.val,hi i.property⟩,rfl⟩
  change N.rank ≤ P.rank at hr
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row] at hr
  have he := Submodule.eq_of_le_of_finrank_le hs hr
  intro x hx
  have h : N.row ⟨x,hx⟩ ∈ Submodule.span K (Set.range P.row) := by
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
  refine ⟨Function.extend (fun i : I => i.val) c 0,fun y hy => ?_⟩
  rw [← sum_coe_sort]
  simp only [Subtype.val_injective.extend_apply]
  simpa only [N,P,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,row_apply,submatrix_apply]
    using (congrFun hc ⟨y,hy⟩).symm

lemma square_basis (A : Finset X) (B : Finset Y) :
    ∃ I ⊆ A, ∃ J ⊆ B, I.card = rankOn M A B ∧ J.card = I.card ∧ rankOn M I J = I.card := by
  obtain ⟨I,hi,hc,hs⟩ := basis_exists M A B
  obtain ⟨J,hj,hd,ht⟩ := basis_exists Mᵀ B I
  have hi' := hs.rank_le
  have hj' := ht.rank_le
  rw [rankOn_transpose] at hd
  rw [rankOn_transpose,rankOn_transpose] at hj'
  have ha := rankOn_le_card M I B
  have hb := rankOn_le_card M I J
  exact ⟨I,hi,J,hj,hc,by omega,by omega⟩

namespace Completion

def Specified (P : X → Y → Prop) (A : Finset X) (B : Finset Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, P x y

lemma Specified.mono {P : X → Y → Prop} (hp : Specified P A B) (hi : I ⊆ A) (hj : J ⊆ B) :
    Specified P I J := fun x hx y hy => hp x (hi hx) y (hj hy)

structure Pivot (P : X → Y → Prop) (I : Finset X) (J : Finset Y) : Prop where
  seen : Specified P I J
  size : J.card = I.card
  full : rankOn M I J = I.card
  maximal : ∀ A B, Specified P A B → rankOn M A B ≤ I.card

lemma pivot_exists [Fintype X] [Fintype Y] (P : X → Y → Prop) :
    ∃ I J, Pivot M P I J := by
  let Z := univ.filter fun p : Finset X × Finset Y => Specified P p.1 p.2
  have hz : Z.Nonempty :=
    ⟨(∅,∅),mem_filter.mpr ⟨mem_univ _,fun _ h => by simp at h⟩⟩
  obtain ⟨⟨A,B⟩,hp,hm⟩ := exists_max_image Z (fun p => rankOn M p.1 p.2) hz
  have hs : Specified P A B := (mem_filter.mp hp).2
  obtain ⟨I,hi,J,hj,hc,hd,he⟩ := square_basis M A B
  refine ⟨I,J,hs.mono hi hj,hd,he,fun W T h => ?_⟩
  rw [hc]
  exact hm (W,T) (mem_filter.mpr ⟨mem_univ _,h⟩)

variable {M} {P : X → Y → Prop}

lemma Pivot.coefficients (h : Pivot M P I J) (x : X) :
    ∃ c : X → K, (∀ j ∈ J, P x j) → ∀ y, (∀ i ∈ I, P i y) → P x y →
      M x y = ∑ i ∈ I, c i * M i y := by
  by_cases hx : ∀ j ∈ J, P x j
  · have hp : Specified P (insert x I) J := by
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact hx
      · exact h.seen _ ha
    have hs := spans_of_rankOn M (subset_insert x I)
      ((h.maximal _ _ hp).trans_eq h.full.symm)
    obtain ⟨c,hc⟩ := hs x (mem_insert_self _ _)
    refine ⟨c,fun _ y hy hxy => ?_⟩
    have hq : Specified P (insert x I) (insert y J) := by
      intro a ha b hb
      rcases mem_insert.mp hb with rfl|hb
      · rcases mem_insert.mp ha with rfl|ha
        · exact hxy
        · exact hy _ ha
      · exact hp _ ha _ hb
    have ht : Spans Mᵀ (insert y J) (insert x I) J := by
      refine spans_of_rankOn _ (subset_insert _ _) ?_
      rw [rankOn_transpose,rankOn_transpose]
      exact (h.maximal _ _ hq).trans (h.full.ge.trans
        (rankOn_mono M (subset_insert _ _) Subset.rfl))
    exact expand_column M ht (mem_insert_self _ _) (mem_insert_self _ _) (subset_insert _ _) hc
  exact ⟨0,fun h => (hx h).elim⟩

lemma Pivot.interpolate [Fintype Y] (h : Pivot M P I J) :
    ∃ L : Matrix X Y K, L.rank ≤ I.card ∧
      ∀ x y, (∀ j ∈ J, P x j) → (∀ i ∈ I, P i y) → P x y → L x y = M x y := by
  choose c hc using h.coefficients
  let L (x : X) (y : Y) := ∑ i ∈ I, c x i * M i y
  have he : Factors L I.card := by
    refine ⟨I,inferInstance,(Fintype.card_coe _).le,fun i x => c x i.val,
      fun i y => M i.val y,fun x y => ?_⟩
    exact (sum_coe_sort I (fun i => c x i * M i y)).symm
  exact ⟨Matrix.of L,he.rank_le,fun x y hx hy hxy => (hc x hx y hy hxy).symm⟩

end Completion
end LogRank.Fractional
