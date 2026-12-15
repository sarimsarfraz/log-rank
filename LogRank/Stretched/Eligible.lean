module
public import LogRank.Stretched.DrawBook
public import LogRank.Stretched.Parents

/-! Capture of a typical output on the list of its strong positions. -/
@[expose] public section
noncomputable section
namespace LogRank.Stretched
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

theorem few_J (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : WeakBound η K d) (he : EraseLaw η I) (j : I) :
    (Rows.draw η I).prob (fun t => D < (Rows.J η K t.1 (t.2 j)).card) ≤ exp (-L/3) := by
  apply le_trans _ (few_strong h.hd h.hD h.hL h.hK h.hk h.hn hb (Rows.coupling η I) hs j)
  refine prob_mono_on _ fun t ht hx => ?_
  have hh : (univ.filter fun i =>
      ¬ weak (Rows.draw η I) Prod.fst (fun y => y.2 j) K i t) = Rows.J η K t.1 (t.2 j) := by
    ext i
    rw [mem_filter,erase_weak he K i j ht,not_not, and_iff_right (mem_univ _)]
  rwa [hh]

theorem book_miss (h : Scale d D (Fintype.card I) K L)
    (hm : ∀ a, η a ≤ 1/K) (hs : small η K d)
    (hb : WeakBound η K d) (he : EraseLaw η I) (j : I) :
    (Rows.draw η I).prob (fun t => ¬ (book h hm j).admissible D K t.1 (t.2 j))
      ≤ exp (-L/4) := by
  let P (s : Finset I) (t : (I → G) × (I → G)) :=
    Rows.J η K t.1 (t.2 j) = s ∧ t.2 j ∉ pages η L j s t.1
  have h₁ : (Rows.draw η I).prob (fun t => ∃ s ∈ sets I D, P s t) ≤ exp (-L/3) := by
    refine (prob_union_le _ (sets I D) P (fun s _ => pages_miss h hs hb he j s)).trans ?_
    refine (mul_le_mul_of_nonneg_right (sets_card h) (by positivity)).trans ?_
    rw [mul_left_comm,← exp_add]
    exact absorb_exp (by linarith only [h.L1])
  have h₂ := few_J h hs hb he j
  refine le_trans ?_ (le_trans ((prob_or _ _ _).trans (add_le_add h₂ h₁)) ?_)
  · refine (Rows.draw η I).prob_mono fun t ht => or_iff_not_imp_left.mpr fun hn => ?_
    exact ⟨_,(mem_sets _).mpr (le_of_not_gt hn),rfl, fun hh => ht ⟨le_of_not_gt hn,hh⟩⟩
  rw [← two_mul]
  exact absorb_exp (by linarith only [h.L1])

end LogRank.Stretched
