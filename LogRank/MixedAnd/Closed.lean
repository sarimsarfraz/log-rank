module
public import LogRank.MixedAnd.Applications

/-!
# Entire rows closed under intersection

The distinct nonzero columns are linearly independent. Bob can
therefore identify his column among at most rank plus one choices.
Alice replies with the entry.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd
open Finset Switching
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

omit [Fintype X] in
private lemma independent {E : Finset (Finset X)}
    (h : ∀ s : E, ∃ x, ∀ t : E, x ∈ t.val ↔ s.val ⊆ t.val) :
    LinearIndependent ℝ (fun s : E => fun x => if x ∈ s.val then (1:ℝ) else 0) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc s
  by_contra hn
  let F := univ.filter fun t : E => c t ≠ 0
  have hs : s ∈ F := mem_filter.mpr ⟨mem_univ _,hn⟩
  obtain ⟨u,hu,hm⟩ := exists_max_image F (fun t => t.val.card) ⟨s,hs⟩
  obtain ⟨x,hx⟩ := h u
  have he := congrFun hc x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
  rw [sum_eq_single u] at he
  · exact (mem_filter.mp hu).2 (by simpa [hx] using he)
  · intro v _ hv
    by_cases h₁ : c v = 0
    · simp [h₁]
    have hs : ¬u.val ⊆ v.val := fun h' =>
      hv (Subtype.ext (eq_of_subset_of_card_le h'
        (hm v (mem_filter.mpr ⟨mem_univ _,h₁⟩)))).symm
    simp [hx,hs]
  simp

theorem intersection_rows (f : X → Y → Bool)
    (hc : ∀ x x', ∃ z, ∀ y, f z y = (f x y && f x' y)) :
    Protocol f (Nat.clog 2 (Switching.rank f + 1) + 1) := by
  let T (y) := univ.filter fun x => f x y = true
  let K := univ.image T
  let E := K.erase ∅
  have meet (L : Finset X) (hl : L.Nonempty) :
      ∃ z, ∀ y, f z y = true ↔ L ⊆ T y := by
    induction L using Finset.induction_on with
    | empty => simp at hl
    | @insert x L hx ih =>
      rcases L.eq_empty_or_nonempty with rfl|hn
      · exact ⟨x,by simp [T]⟩
      obtain ⟨u,hu⟩ := ih hn
      obtain ⟨z,hz⟩ := hc x u
      refine ⟨z,fun y => ?_⟩
      rw [hz,Bool.and_eq_true,hu]
      simp [T,insert_subset_iff]
  let V : E → X → ℝ := fun s x => if x ∈ s.val then 1 else 0
  have hi : LinearIndependent ℝ V := by
    apply independent
    intro s
    obtain ⟨z,hz⟩ := meet s.val (nonempty_iff_ne_empty.mpr (mem_erase.mp s.property).1)
    refine ⟨z,fun t => ?_⟩
    obtain ⟨y,_,hy⟩ := mem_image.mp (mem_erase.mp t.property).2
    rw [← hy,← hz]
    simp [T]
  have hE : E.card ≤ Switching.rank f := by
    have h := linearIndependent_iff_card_eq_finrank_span.mp hi
    rw [Fintype.card_coe] at h
    rw [h,Switching.rank,Matrix.rank_eq_finrank_span_cols]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨s,rfl⟩
    obtain ⟨y,_,hy⟩ := mem_image.mp (mem_erase.mp s.property).2
    refine ⟨y,?_⟩
    funext x
    simp [V,← hy,T,bit]
  have hK : K.card ≤ Switching.rank f + 1 := by
    by_cases he : ∅ ∈ K
    · rw [← card_erase_add_one he]
      exact Nat.succ_le_succ hE
    rw [show K = E from (erase_eq_of_notMem he).symm]
    exact hE.trans (Nat.le_succ _)
  let idx (y : Y) : K := ⟨T y,mem_image_of_mem _ (mem_univ y)⟩
  let e := Fintype.equivFin K
  let answer (i : Fin (Fintype.card K)) (x : X) := decide (x ∈ (e.symm i).val)
  have hp := Protocol.select (fun y => e (idx y)) (fun i _ x => answer i x)
    (n := 1) (fun i => .bob (answer i) (fun b _ _ => b) 0 (fun b => .leaf b _))
  have he (x : X) (y : Y) : answer (e (idx y)) x = f x y := by simp [answer,idx,T]
  have h := hp.flip
  simp only [he,Fintype.card_coe] at h
  exact h.mono (by rw [Nat.add_comm 1]; exact Nat.add_le_add_right (Nat.clog_mono_right _ hK) _)

end LogRank.MixedAnd
