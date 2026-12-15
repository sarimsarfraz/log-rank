module

public import LogRank.ScaleAffine.Tags

/-!
# Counting active positions under a single replacement
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel
open scoped Classical Matrix

open Function

variable {I α : Type} [Fintype I]

def tally (p : α → Prop) (f : I → α) : ℕ := #{i | p (f i)}

lemma tally_le (p : α → Prop) (f : I → α) : tally p f ≤ Fintype.card I :=
  card_le_univ _

lemma tally_pos {p : α → Prop} {f : I → α} {i : I} (h : p (f i)) :
    0 < tally p f :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩

variable [DecidableEq I] {p : α → Prop} {f : I → α} {i : I} {t : α}

lemma tally_update (h : ¬ p t) (i : I) :
    tally p (update f i t) = (univ.filter (fun j => p (f j)) |>.erase i).card := by
  unfold tally
  congr 1
  ext j
  by_cases he : j = i
  · subst j; simp [h]
  simp [he,update_of_ne]

lemma tally_update_le (h : ¬ p t) (f : I → α) (i : I) :
    tally p (update f i t) ≤ tally p f := by
  rw [tally_update h i]
  exact card_le_card (erase_subset _ _)

lemma tally_update_lt (ha : p (f i)) (h : ¬ p t) :
    tally p (update f i t) < tally p f := by
  rw [tally_update h i]
  exact card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ _,ha⟩)

end LogRank.ScaleAffine
