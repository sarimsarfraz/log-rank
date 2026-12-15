module
public import LogRank.MonoidRows.Parents
public import LogRank.Stretched.Catalog

/-! A typical output has at most D strong input positions. -/
@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Heat Entropy Entropy.Law Finset Real Stretched
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

theorem erase_weak (K : ℝ) (i j : I) {t} (ht : 0 < draw η I t) :
    weak (draw η I) Prod.fst (fun u => u.2 j) K i t ↔ i ∉ J η K t.1 (t.2 j) := by
  rw [weak,F_given_erase η i j ht,J,mem_filter,and_iff_right (mem_univ i),not_lt]

theorem few_J (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.WeakBound η K d) (j : I) :
    (draw η I).prob (fun t => D < (J η K t.1 (t.2 j)).card) ≤ exp (-L/3) := by
  apply le_trans _ (few_strong h.hd h.hD h.hL h.hK h.hk h.hn hb (coupling η I) hs j)
  refine prob_mono_on _ fun t ht hx => ?_
  have hh : (univ.filter fun i =>
      ¬ weak (draw η I) Prod.fst (fun y => y.2 j) K i t) = J η K t.1 (t.2 j) := by
    ext i
    rw [mem_filter,erase_weak K i j ht,not_not,and_iff_right (mem_univ _)]
  rwa [hh]

end LogRank.MonoidRows
