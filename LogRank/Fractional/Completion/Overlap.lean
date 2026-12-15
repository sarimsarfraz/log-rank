module
public import LogRank.Fractional.Completion.Support

/-!
# Rank of a large rectangle in a translation matrix

Choose a full-rank square submatrix. Translate the rows and columns
together so that all products are unchanged. The expected number of
rows and columns missed by the rectangle controls the rank loss.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Finset Matrix
open scoped Classical

variable {X Y : Type} {K : Type*} [Field K]

lemma sum_filter_swap (S : Finset X) (T : Finset Y) (P : X → Y → Prop)
    [∀ x y, Decidable (P x y)] :
    ∑ x ∈ S, (T.filter fun y => P x y).card = ∑ y ∈ T, (S.filter fun x => P x y).card := by
  simp_rw [card_filter]
  rw [sum_comm]

lemma rankOn_filter (M : Matrix X Y K) (I : Finset X) (J : Finset Y)
    (P : X → Prop) (Q : Y → Prop) [DecidablePred P] [DecidablePred Q] :
    rankOn M I J ≤ rankOn M (I.filter P) (J.filter Q) +
      (I.filter fun x => ¬P x).card + (J.filter fun y => ¬Q y).card := by
  have h₁ := rankOn_union M (I.filter P) (I.filter fun x => ¬P x) J
  have h₂ := rankOn_union Mᵀ (J.filter Q) (J.filter fun y => ¬Q y) (I.filter P)
  rw [filter_union_filter_not_eq] at h₁
  rw [filter_union_filter_not_eq,rankOn_transpose,rankOn_transpose] at h₂
  have hr := rankOn_le_card M (I.filter fun x => ¬P x) J
  have hc := rankOn_le_card Mᵀ (J.filter fun y => ¬Q y) (I.filter P)
  omega

variable {G : Type} [Group G] [Fintype G]

omit [Group G] in
lemma sum_shift_missing (T : Finset G) (I : Finset X) (u : X → Equiv.Perm G) :
    ∑ g, (I.filter fun x => u x g ∉ T).card = I.card * Tᶜ.card := by
  rw [sum_filter_swap]
  refine sum_const_nat fun x _ => ?_
  rw [card_filter,Equiv.sum_comp (u x) (fun y => if y ∉ T then (1:ℕ) else 0),
    ← card_filter]
  exact congrArg card (by ext; simp)

omit [Fintype G] in
lemma rankOn_translated (f : G → K) (X Y I J : Finset G) (g : G) :
    rankOn (products f) I J ≤ rankOn (products f) X Y +
      (I.filter fun x => x*g ∉ X).card + (J.filter fun y => g⁻¹*y ∉ Y).card := by
  refine le_trans (rankOn_filter _ _ _ (fun x => x*g ∈ X) (fun y => g⁻¹*y ∈ Y))
    (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _)
  let A := I.filter fun x => x*g ∈ X
  let B := J.filter fun y => g⁻¹*y ∈ Y
  let i : A → X := fun x => ⟨x.val*g,(mem_filter.mp x.property).2⟩
  let j : B → Y := fun y => ⟨g⁻¹*y.val,(mem_filter.mp y.property).2⟩
  let N := (products f).submatrix (fun x : X => x.val) (fun y : Y => y.val)
  have he : (products f).submatrix (fun x : A => x.val) (fun y : B => y.val) =
      N.submatrix i j := by
    ext x y
    simp [N,products,i,j,mul_assoc]
  unfold rankOn
  rw [he]
  exact N.rank_submatrix_le i j

lemma product_rank_overlap (f : G → K) (X Y : Finset G) :
    Fintype.card G * (products f).rank ≤ Fintype.card G * rankOn (products f) X Y +
      (products f).rank * (Xᶜ.card + Yᶜ.card) := by
  obtain ⟨I,_,J,_,hi,hj,he⟩ := square_basis (products f) univ univ
  rw [rankOn_univ] at hi
  have hx : (∑ g, (I.filter fun x => x*g ∉ X).card) = I.card * Xᶜ.card :=
    sum_shift_missing X I (fun x => Equiv.mulLeft x)
  have hy : (∑ g, (J.filter fun y => g⁻¹*y ∉ Y).card) = J.card * Yᶜ.card :=
    sum_shift_missing Y J (fun y => (Equiv.inv G).trans (Equiv.mulRight y))
  have h := sum_le_sum (s := univ) (fun g _ => rankOn_translated f X Y I J g)
  rw [sum_add_distrib,sum_add_distrib,hx,hy,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    card_univ,he,hj,hi] at h
  rwa [mul_add,← add_assoc]

lemma product_rank_twice (f : G → K) (X Y : Finset G)
    (hd : 2 * (Xᶜ.card + Yᶜ.card) ≤ Fintype.card G) :
    (products f).rank ≤ 2 * rankOn (products f) X Y := by
  have ho := product_rank_overlap f X Y
  refine Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := G))
  nlinarith only [ho,Nat.mul_le_mul_left (products f).rank hd]

end LogRank.Fractional
