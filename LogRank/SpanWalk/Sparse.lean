module
public import LogRank.Ordered

/-! Sparse lists preserving the first nonzero entry of every column. -/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}


/-- A first nonzero row for each column, with ties broken by a common order.
The retained rows are independent regardless of later cancellations. -/
private theorem triangular [Fintype I] (g : I → Z → ℝ) (u : I → ℕ)
    (hu : Function.Injective u)
    (h : ∀ i, ∃ z, g i z ≠ 0 ∧ ∀ j, u j < u i → g j z = 0) :
    LinearIndependent ℝ g := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro f he i
  by_contra hi
  let L := univ.filter fun j => f j ≠ 0
  obtain ⟨a,ha,hmax⟩ := exists_max_image L u ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨z,hz,hzero⟩ := h a
  have hh := congrFun he z
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
  rw [sum_eq_single a _ (by simp)] at hh
  · exact mul_ne_zero (mem_filter.mp ha).2 hz hh
  intro j _ hj
  by_cases hf : f j = 0
  · rw [hf,zero_mul]
  have hlt := lt_of_le_of_ne (hmax j (mem_filter.mpr ⟨mem_univ _,hf⟩)) (fun he => hj (hu he))
  rw [hzero j hlt,mul_zero]

theorem sparse [Fintype I] [Fintype Z] {g : I → Z → ℝ} (hg : Factors g n) (key : I → ℕ) :
    ∃ J : Finset I, J.card ≤ n ∧ ∀ i z, g i z ≠ 0 →
      ∃ j ∈ J, key j ≤ key i ∧ g j z ≠ 0 := by
  let e := Fintype.equivFin I
  let u (i : I) := key i * Fintype.card I + (e i).val
  have mono (i j : I) (h : key i < key j) : u i < u j := by
    have hh := Nat.mul_le_mul_right (Fintype.card I) h
    rw [Nat.succ_mul] at hh
    unfold u
    have := (e i).isLt
    omega
  have inj : Function.Injective u := by
    intro i j he
    have h : key i = key j := by
      rcases lt_trichotomy (key i) (key j) with h|h|h
      · exact False.elim ((mono i j h).ne he)
      · exact h
      · exact False.elim ((mono j i h).ne he.symm)
    unfold u at he
    rw [h] at he
    exact e.injective (Fin.ext (Nat.add_left_cancel he))
  let J := univ.filter fun i => ∃ z, g i z ≠ 0 ∧ ∀ j, u j < u i → g j z = 0
  refine ⟨J,?_,?_⟩
  · let f : J → Z → ℝ := fun i => g i.val
    have hl : LinearIndependent ℝ f := by
      apply triangular f (fun i => u i.val) (inj.comp Subtype.val_injective)
      intro i
      obtain ⟨z,hz,ht⟩ := (mem_filter.mp i.property).2
      exact ⟨z,hz,fun j => ht j.val⟩
    have hr : (Matrix.of f).rank ≤ n := (hg.restrict Subtype.val id).rank_le
    rw [Matrix.rank_eq_finrank_span_row] at hr
    rw [← Fintype.card_coe,linearIndependent_iff_card_eq_finrank_span.mp hl]
    exact hr
  intro i z hi
  let L := univ.filter fun j => g j z ≠ 0
  have hi' : i ∈ L := mem_filter.mpr ⟨mem_univ _,hi⟩
  obtain ⟨a,ha,hmin⟩ := exists_min_image L u ⟨i,hi'⟩
  have hn := (mem_filter.mp ha).2
  refine ⟨a,mem_filter.mpr ⟨mem_univ _,z,hn,?_⟩,le_of_not_gt (fun he =>
    (mono i a he).not_ge (hmin i hi')),hn⟩
  intro j hj
  by_contra h
  exact hj.not_ge (hmin j (mem_filter.mpr ⟨mem_univ _,h⟩))

lemma ordered_cut (J : Finset I) (key : I → ℕ) (h : n ≤ J.card) :
    ∃ L ⊆ J, L.card = n ∧ ∀ i ∈ L, ∀ j ∈ J \ L, key i ≤ key j := by
  induction n generalizing J with
  | zero => exact ⟨∅,empty_subset _,by simp⟩
  | succ n ih =>
    obtain ⟨i,hi,hmin⟩ := J.exists_min_image key (card_pos.mp (by omega))
    have he : n ≤ (J.erase i).card := by rw [card_erase_of_mem hi]; omega
    obtain ⟨L,hL,hc,hle⟩ := ih _ he
    have hi' : i ∉ L := fun hu => notMem_erase _ _ (hL hu)
    refine ⟨insert i L, insert_subset hi (hL.trans (erase_subset _ _)), ?_, ?_⟩
    · rw [card_insert_of_notMem hi',hc]
    intro a ha j hj0
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj0
    rcases mem_insert.mp ha with rfl|ha
    · exact hmin _ hj
    exact hle _ ha _ (mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨fun h => hj' (mem_insert.mpr (.inl h)),hj⟩,fun h => hj' (mem_insert.mpr (.inr h))⟩)

lemma half (J : Finset I) (key : I → ℕ) (h : J.card ≤ 2^(n+1)) :
    ∃ L ⊆ J, L.card ≤ 2^n ∧ (J \ L).card ≤ 2^n ∧
      ∀ i ∈ L, ∀ j ∈ J \ L, key i ≤ key j := by
  obtain ⟨L,hL,hc,ho⟩ := ordered_cut J key (min_le_left J.card (2^n))
  rw [pow_succ] at h
  refine ⟨L,hL,by omega,?_,ho⟩
  rw [card_sdiff_of_subset hL]
  omega

end LogRank.SpanWalk
