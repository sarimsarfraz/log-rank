module
public import LogRank.MarkedRows.Spec

/-!
# Clipping the largest atoms

Given arbitrary nonnegative weights, clip all atoms at the mass missed
by a top-N list divided by N. The clipped mass dominates that miss,
and every clipped atom is at most one N-th of the new mass. This is
also valid for zero total mass and for alphabets smaller than N.
-/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Entropy Entropy.Law Heat Finset Real
open scoped Classical

variable {A : Type}

private lemma top_entries (w : A → ℝ) (s : Finset A) (N : ℕ) :
    ∃ t ⊆ s, t.card ≤ N ∧
      ∀ a ∈ s, a ∉ t → t.card = N ∧ ∀ b ∈ t, w a ≤ w b := by
  induction N generalizing s with
  | zero => exact ⟨∅,empty_subset _,by simp⟩
  | succ N ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a,ha,hmax⟩ := s.exists_max_image w hs
      obtain ⟨t,ht,hc,hh⟩ := ih (s.erase a)
      have he := card_insert_of_notMem (show a ∉ t from fun hx => (mem_erase.mp (ht hx)).1 rfl)
      refine ⟨insert a t,insert_subset ha (ht.trans (erase_subset _ _)),by omega,?_⟩
      intro b hb hn
      have hbt := hh b (mem_erase.mpr ⟨fun h => hn (mem_insert.mpr (Or.inl h)),hb⟩)
        (fun h => hn (mem_insert.mpr (Or.inr h)))
      refine ⟨by omega,fun c hc => ?_⟩
      rcases mem_insert.mp hc with rfl|hc
      · exact hmax b hb
      exact hbt.2 _ hc
    simp [not_nonempty_iff_eq_empty.mp hs]

theorem clip [Fintype A] (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (N : ℕ) (hN : 0 < N) :
    ∃ (t : Finset A) (v : A → ℝ), t.card ≤ N ∧
      (∀ a, 0 ≤ v a ∧ v a ≤ w a) ∧
      (∑ a, if a ∉ t then w a else 0) ≤ ∑ a, v a ∧
      ∀ a, (N:ℝ) * v a ≤ ∑ b, v b := by
  obtain ⟨t,_,ht,hmax⟩ := top_entries w univ N
  let b := ∑ a, if a ∉ t then w a else 0
  let c := b / N
  let v (a : A) := min (w a) c
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hb : 0 ≤ b := sum_nonneg fun a _ => by split <;> [exact hw a; exact le_rfl]
  have hc : 0 ≤ c := div_nonneg hb hp.le
  have hv (a) : 0 ≤ v a := le_min (hw a) hc
  have he : (N:ℝ) * c = b := mul_div_cancel₀ _ hp.ne'
  have hu : b ≤ ∑ a, v a := by
    by_cases hh : ∃ a, a ∉ t ∧ c < w a
    · obtain ⟨a,ha,ha'⟩ := hh
      obtain ⟨ht',hh'⟩ := hmax a (mem_univ a) ha
      calc
        _ = ∑ _a ∈ t, c := by rw [sum_const,nsmul_eq_mul,ht',he]
        _ ≤ ∑ a ∈ t, v a := sum_le_sum fun i hi => le_min (ha'.le.trans (hh' i hi)) le_rfl
        _ ≤ _ := sum_le_univ_sum_of_nonneg hv
    push Not at hh
    refine sum_le_sum fun a _ => ?_
    split
    next ha => exact le_min le_rfl (hh a ha)
    exact hv a
  exact ⟨t,v,ht,fun a => ⟨hv a,min_le_left _ _⟩,hu,
    fun _ => (mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le).trans (he.le.trans hu)⟩

end LogRank.MarkedRows
