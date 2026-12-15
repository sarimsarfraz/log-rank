module
public import LogRank.Ordered.Factors
public import LogRank.Ordered.Mass

/-! Clear a sparse support by keeping light rows and deleting the supports of a basis. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {s : ℕ → X → Y → ℝ}

open Matrix TwoThirds
variable {P : X → Y → Prop} {R : ℕ}

def Detected (P : X → Y → Prop) (R : ℕ) : Prop :=
  ∃ f : X → Y → ℝ, Factors f R ∧ ∀ x y, P x y ↔ f x y ≠ 0

lemma light_rows (h : 4*R*mass S T P ≤ S.card*T.card) :
    ∃ U ⊆ S, S.card ≤ 2*U.card ∧
      ∀ x ∈ U, 2*R*(T.filter (P x)).card ≤ T.card := by
  let good (x) := 2*R*(T.filter (P x)).card ≤ T.card
  let U := S.filter good
  refine ⟨U,filter_subset _ _,?_,fun _ hx => (mem_filter.mp hx).2⟩
  rcases Nat.eq_zero_or_pos T.card with ht|ht
  · have he : U = S := filter_true_of_mem fun x _ => by
      have hc := card_filter_le T (P x)
      unfold good
      rw [show (T.filter (P x)).card = 0 by omega,mul_zero]
      exact Nat.zero_le _
    rw [he]
    omega
  let W := S \ U
  have hc : W.card = S.card - U.card := card_sdiff_of_subset (filter_subset _ _)
  have hw : W.card*T.card ≤ 2*R*mass S T P := by
    rw [mass_rows,← sum_const_nat (s := W) (f := fun _ => T.card) (fun _ _ => rfl)]
    simp only [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset (show W ⊆ S from sdiff_subset))
    apply sum_le_sum
    intro x hx
    have hu := mem_sdiff.mp hx
    exact le_of_not_ge (fun he => hu.2 (mem_filter.mpr ⟨hu.1,he⟩))
  have hw' : 2*W.card ≤ S.card := by
    apply Nat.le_of_mul_le_mul_right _ ht
    nlinarith only [h,hw]
  omega

lemma row_basis (hp : Detected P R) (U : Finset X) (T : Finset Y) :
    ∃ I ⊆ U, I.card ≤ R ∧ ∀ y ∈ T, (∀ x ∈ I, ¬P x y) → ∀ x ∈ U, ¬P x y := by
  obtain ⟨f,hf,hp⟩ := hp
  let M := Matrix.of fun (x : U) (y : T) => f x y
  obtain ⟨ι,b,hb,hs,hli⟩ := exists_linearIndependent' ℝ M.row
  let _ := Fintype.ofInjective b hb
  let I := univ.image (fun i => (b i).val)
  have hi (i) : (b i).val ∈ I := mem_image_of_mem _ (mem_univ _)
  refine ⟨I,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (b i).property
  · have hc : Fintype.card ι = M.rank := by
      rw [rank_eq_finrank_span_row,← hs]
      exact linearIndependent_iff_card_eq_finrank_span.mp hli
    refine card_image_le.trans ?_
    rw [card_univ,hc]
    exact (hf.restrict (fun x : U => x.val) (fun y : T => y.val)).rank_le
  · intro y hy hh x hx he
    have hz (i) : f (b i) y = 0 :=
      not_ne_iff.mp ((hp _ _).not.mp (hh _ (hi i)))
    have hx' : M.row ⟨x,hx⟩ ∈ Submodule.span ℝ (Set.range (M.row ∘ b)) := by
      rw [hs]
      exact Submodule.subset_span (Set.mem_range_self _)
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx'
    apply (hp _ _).mp he
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
      M,row_apply,of_apply,hz,mul_zero,sum_const_zero] using
        (congrFun ha ⟨y,hy⟩).symm

theorem clear (hp : Detected P R) (hr : 0 < R) (h : 4*R*mass S T P ≤ S.card*T.card) :
    ∃ U ⊆ S, ∃ V ⊆ T, S.card*T.card ≤ 4*(U.card*V.card) ∧
      ∀ x ∈ U, ∀ y ∈ V, ¬P x y := by
  obtain ⟨U,hu,hs,hl⟩ := light_rows h
  obtain ⟨I,hi,hc,hb⟩ := row_basis hp U T
  let D := I.biUnion fun x => T.filter (P x)
  have hd : D ⊆ T := biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hD : 2*D.card ≤ T.card := by
    apply Nat.le_of_mul_le_mul_left _ hr
    calc
      _ = 2*R*D.card := by ring
      _ ≤ 2*R*(∑ x ∈ I, (T.filter (P x)).card) :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _x ∈ I, T.card := by
        rw [mul_sum]
        exact sum_le_sum fun x hx => hl x (hi hx)
      _ ≤ R*T.card := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hc
  refine ⟨U,hu,T \ D,sdiff_subset,?_,?_⟩
  · have hT : T.card ≤ 2*(T \ D).card := by rw [card_sdiff_of_subset hd]; omega
    exact (Nat.mul_le_mul hs hT).trans_eq (by ring)
  · intro x hx y hy
    obtain ⟨ht,he⟩ := mem_sdiff.mp hy
    exact hb y ht (fun i hh hm => he (mem_biUnion.mpr ⟨i,hh,mem_filter.mpr ⟨ht,hm⟩⟩)) x hx

end LogRank.Ordered
