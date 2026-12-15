module
public import LogRank.MarkedRows.Book
public import LogRank.MonoidRows.Rigidity.Lists

/-!
# Recovering the two records from their labels and marked union

The true parent set is contained in every short subtuple that lists the
true output, except on a small event. Thus minimization uses only the
marked union and the two labels. Recovery of the two sets as sets does
not require disjointness of the input positions.
-/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Entropy Entropy.Law Heat MonoidRows Finset Real
open Stretched (small sets mem_sets prob_or prob_mono_on prob_union_le absorb_exp)
open scoped Classical

variable {I A : Type}

def Least (book : Finset (I × A) → Finset A) (a : A) (T U : Finset (I × A)) : Prop :=
  U ⊆ T ∧ a ∈ book U ∧ ∀ V ⊆ T, a ∈ book V → U ⊆ V

def least (book : Finset (I × A) → Finset A) (a : A) (T : Finset (I × A)) : Finset (I × A) :=
  if h : ∃ U, Least book a T U then h.choose else ∅

lemma Least.unique {book : Finset (I × A) → Finset A} {a : A} {T U : Finset (I × A)}
    (h : Least book a T U) : least book a T = U := by
  have he : ∃ U, Least book a T U := ⟨U,h⟩
  rw [least,dite_eq_left he]
  have hh := he.choose_spec
  exact Subset.antisymm (hh.2.2 _ h.1 h.2.1) (h.2.2 _ hh.1 hh.2.1)

variable [Fintype I] [DecidableEq I] [Fintype A] [AddCommMonoid A]
  {η : Law A} {K L : ℝ} {d D : ℕ} {book : Finset (I × A) → Finset A}

def otherLists (book : Finset (I × A) → Finset A) (D : ℕ) (i : I) (x : I → A) : Finset A :=
  ((sets I D).filter fun s => i ∉ s).biUnion fun s => book (graph s x)

omit [Fintype A] [AddCommMonoid A] in
lemma otherLists_depends (book : Finset (I × A) → Finset A) (D : ℕ) (i : I)
    (x y : I → A) (he : ∀ k, k ≠ i → x k = y k) :
    otherLists book D i x = otherLists book D i y := by
  apply biUnion_congr rfl
  intro s hs
  exact congrArg book (graph_eq fun k hk => he _ fun he => (mem_filter.mp hs).2 (he ▸ hk))

def Recoverable (book : Finset (I × A) → Finset A) (η : Law A) (K : ℝ) (D : ℕ)
    (t : (I → A) × (I → A)) (j : I) : Prop :=
  listed book (record η K D t j) ∧
  ∀ i ∈ J η K t.1 (t.2 j), t.2 j ∉ otherLists book D i t.1

namespace Indexed

lemma other_card (h : Scale d D (Fintype.card I) K L) (hc : Indexed η K L D book)
    (i : I) (x : I → A) : ((otherLists book D i x).card:ℝ) ≤ exp L := by
  let S := (sets I D).filter fun s => i ∉ s
  have hs : (S.card:ℝ) ≤ exp (L/80) :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (sets_card h)
  calc
    _ ≤ ∑ s ∈ S, ((book (graph s x)).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s := S) (t := fun s => book (graph s x)))
    _ ≤ ∑ _s ∈ S, exp (L/10) := sum_le_sum fun _ _ => hc.card _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]
      linarith only [h.L1]

lemma recoverable_error (h : Scale d D (Fintype.card I) K L)
    (hs : small η K d) (hb : MonoidHeat.ShortBound η K d)
    (hc : Indexed η K L D book) (j : I) :
    (draw η I).prob (fun t => ¬ Recoverable book η K D t j) ≤ exp (-L/5) := by
  let μ := draw η I
  let bad (i : I) (t : (I → A) × (I → A)) :=
    i ∈ J η K t.1 (t.2 j) ∧ t.2 j ∈ otherLists book D i t.1
  have hu := prob_union_le μ univ bad fun i _ => Rigidity.prob_strong_list η K i j
    (otherLists book D i) (otherLists_depends book D i) (other_card h hc i) h.hk
  rw [card_univ] at hu
  have hv : (Fintype.card I:ℝ) * (exp L * K ^ (-(1/50:ℝ))) ≤ exp (-L/4) := by
    refine (mul_le_mul h.nL (mul_le_mul_of_nonneg_left h.weak_scale (exp_pos _).le)
      (mul_nonneg (exp_pos _).le (rpow_nonneg h.Kpos.le _)) (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [h.L1]
  refine (μ.prob_mono ?_).trans (((prob_or _ _ _).trans
    (add_le_add (listed_error h hs hb hc j) (hu.trans hv))).trans ?_)
  · intro t ht
    refine or_iff_not_imp_left.mpr fun hl => ?_
    unfold Recoverable at ht
    push Not at ht
    obtain ⟨i,hi,he⟩ := ht (not_not.mp hl)
    exact ⟨i,mem_univ _,hi,he⟩
  rw [← two_mul]
  exact absorb_exp (by linarith only [h.L1])

lemma recover (hc : Indexed η K L D book) {t : (I → A) × (I → A)} {j : I}
    (h : Recoverable book η K D t j) {T : Finset (I × A)}
    (hu : (record η K D t j).2 ⊆ T) (hv : T ⊆ graph univ t.1) :
    least book (t.2 j) T = (record η K D t j).2 := by
  refine Least.unique ⟨hu,h.1,?_⟩
  intro V hV ha
  let s := V.image Prod.fst
  have hs : s.card ≤ D := card_image_le.trans (hc.size (t.2 j,V) ha)
  have he : graph s t.1 = V := graph_of_subset (hV.trans hv)
  have hj : J η K t.1 (t.2 j) ⊆ s := by
    intro i hi
    by_contra hn
    apply h.2 i hi
    exact mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨(mem_sets _).mpr hs,hn⟩,he.symm ▸ ha⟩
  rw [record_snd]
  unfold marks
  split
  · exact (graph_mono hj _).trans he.le
  · exact empty_subset _

end Indexed

theorem good_book (h : Scale d D (Fintype.card I) K L)
    (hs : small η K d) (hb : MonoidHeat.ShortBound η K d) :
    ∃ book, GoodBook (I := I) η K L D book := by
  obtain ⟨book,hc⟩ := indexed_book h hs hb
  let recov (a b : A) (T : Finset (I × A)) := ((a,least book a T),(b,least book b T))
  refine ⟨book,hc.card,hc.size,Indexed.listed_error h hs hb hc,recov,fun j k => ?_⟩
  refine ((draw η I).prob_mono ?_).trans (((prob_or _ _ _).trans
    (add_le_add (Indexed.recoverable_error h hs hb hc j)
      (Indexed.recoverable_error h hs hb hc k))).trans ?_)
  · intro t ht
    by_contra! h
    apply ht
    let U := (record η K D t j).2
    let V := (record η K D t k).2
    have hT : U ∪ V ⊆ graph univ t.1 := union_subset (marks_subset _ _ _) (marks_subset _ _ _)
    have h₁ := hc.recover h.1 (subset_union_left (s₁ := U) (s₂ := V)) hT
    have h₂ := hc.recover h.2 (subset_union_right (s₁ := U) (s₂ := V)) hT
    exact Prod.ext (Prod.ext rfl h₁) (Prod.ext rfl h₂)
  rw [← two_mul]
  exact absorb_exp (by linarith only [h.L1,h.priceD])

end LogRank.MarkedRows
