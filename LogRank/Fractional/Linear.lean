module
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Row bases on rectangles

We retain the original row indices when choosing a basis. This makes
it possible to extend a linear relation beyond a sampled set of
columns, using a second rectangle whose column basis is already known.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Finset Matrix
open scoped Classical

variable {X Y K : Type*} [Field K] (M : Matrix X Y K)

/-- Ordinary rank of the indicated submatrix. -/
def rankOn (A : Finset X) (B : Finset Y) : ℕ :=
  (M.submatrix (fun x : A => x.val) (fun y : B => y.val)).rank

lemma rankOn_univ [Fintype X] [Fintype Y] : rankOn M univ univ = M.rank :=
  M.rank_submatrix (Equiv.subtypeUnivEquiv (mem_univ : ∀ x : X, x ∈ univ))
    (Equiv.subtypeUnivEquiv (mem_univ : ∀ y : Y, y ∈ univ))

lemma rankOn_transpose (A : Finset X) (B : Finset Y) : rankOn Mᵀ B A = rankOn M A B := by
  unfold rankOn
  rw [← transpose_submatrix, rank_transpose]

lemma rankOn_le_card (A : Finset X) (B : Finset Y) : rankOn M A B ≤ A.card :=
  (rank_le_card_height _).trans_eq (Fintype.card_coe _)

/-- The rows in S suffice to expand all rows in A on the columns B. -/
def Spans (A : Finset X) (B : Finset Y) (S : Finset X) : Prop :=
  ∀ x ∈ A, ∃ c : X → K, ∀ y ∈ B, M x y = ∑ i ∈ S, c i * M i y

lemma basis_exists (A : Finset X) (B : Finset Y) :
    ∃ S ⊆ A, S.card = rankOn M A B ∧ Spans M A B S := by
  let N := M.submatrix (fun x : A => x.val) (fun y : B => y.val)
  obtain ⟨ι,b,hb,hspan,hli⟩ := exists_linearIndependent' K N.row
  let : Fintype ι := Fintype.ofInjective b hb
  let a (i : ι) : X := b i
  have ha : Function.Injective a := Subtype.val_injective.comp hb
  refine ⟨univ.image a,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (b i).property
  · rw [card_image_of_injective _ ha,card_univ]
    change Fintype.card ι = N.rank
    rw [rank_eq_finrank_span_row,← hspan]
    exact linearIndependent_iff_card_eq_finrank_span.mp hli
  intro x hx
  have hx' : N.row ⟨x,hx⟩ ∈ Submodule.span K (Set.range (N.row ∘ b)) := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx'
  refine ⟨Function.extend a d 0,fun y hy => ?_⟩
  rw [sum_image ha.injOn]
  simp only [ha.extend_apply]
  simpa only [N, a, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    row_apply, submatrix_apply] using (congrFun hd ⟨y,hy⟩).symm

variable {M} {A S : Finset X} {B : Finset Y}

lemma Spans.rank_le (h : Spans M A B S) : rankOn M A B ≤ rankOn M S B := by
  choose c hc using h
  let U : Matrix A S K := Matrix.of fun x i => c x.val x.property i.val
  let V := M.submatrix (fun i : S => i.val) (fun y : B => y.val)
  have he : M.submatrix (fun x : A => x.val) (fun y : B => y.val) = U * V := by
    ext x y
    rw [Matrix.mul_apply, submatrix_apply, hc _ x.property _ y.property]
    exact (sum_coe_sort S (fun i => c x.val x.property i * M i y.val)).symm
  unfold rankOn
  rw [he]
  exact rank_mul_le_right _ _

lemma Spans.le_card (h : Spans M A B S) : rankOn M A B ≤ S.card :=
  h.rank_le.trans (rankOn_le_card _ _ _)

lemma Spans.extend {B' : Finset Y} {S' : Finset X} (h : Spans M A B S)
    (hb : B' ⊆ B) (hs : S ⊆ S') : Spans M A B' S' := by
  intro x hx
  obtain ⟨c,hc⟩ := h x hx
  refine ⟨fun i => if i ∈ S then c i else 0,fun y hy => ?_⟩
  rw [hc _ (hb hy)]
  simp only [ite_mul,zero_mul,← sum_filter]
  rw [filter_mem_eq_inter,inter_eq_right.mpr hs]

variable (M)

/-- Subadditivity for a union of row sets. The column sets of the
covering rectangles may be larger than the target column set. -/
lemma rankOn_cover {ι : Type*} (J : Finset ι) (U : ι → Finset X) (V : ι → Finset Y)
    (ha : A ⊆ J.biUnion U) (hb : ∀ j ∈ J, B ⊆ V j) :
    rankOn M A B ≤ ∑ j ∈ J, rankOn M (U j) (V j) := by
  choose W _ hw hs using fun j => basis_exists M (U j) (V j)
  have h : Spans M A B (J.biUnion W) := by
    intro x hx
    obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp (ha hx)
    exact ((hs j).extend (hb j hj) (fun _ hi => mem_biUnion.mpr ⟨j,hj,hi⟩)) x hx'
  exact h.le_card.trans (card_biUnion_le.trans_eq (sum_congr rfl fun j _ => hw j))

lemma rankOn_union (A₁ A₂ : Finset X) (B : Finset Y) :
    rankOn M (A₁ ∪ A₂) B ≤ rankOn M A₁ B + rankOn M A₂ B := by
  obtain ⟨S₁,_,h₁,hs₁⟩ := basis_exists M A₁ B
  obtain ⟨S₂,_,h₂,hs₂⟩ := basis_exists M A₂ B
  have h : Spans M (A₁ ∪ A₂) B (S₁ ∪ S₂) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact (hs₁.extend Subset.rfl subset_union_left) x h
    · exact (hs₂.extend Subset.rfl subset_union_right) x h
  exact h.le_card.trans ((card_union_le _ _).trans_eq (congrArg₂ (·+·) h₁ h₂))

/-- Extend the same coefficients from T to y by expanding column y
on all participating rows. -/
lemma expand_column {T : Finset Y} {x : X} {y : Y} {c : X → K}
    (h : Spans Mᵀ B A T) (hx : x ∈ A) (hy : y ∈ B) (hs : S ⊆ A)
    (hc : ∀ z ∈ T, M x z = ∑ i ∈ S, c i * M i z) :
    M x y = ∑ i ∈ S, c i * M i y := by
  obtain ⟨d,hd⟩ := h y hy
  simp only [transpose_apply] at hd
  rw [hd x hx]
  calc
    _ = ∑ z ∈ T, ∑ i ∈ S, c i * (d z * M i z) := by
      refine sum_congr rfl fun z hz => ?_
      rw [hc z hz,mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_sum,hd i (hs hi)]

end LogRank.Fractional
