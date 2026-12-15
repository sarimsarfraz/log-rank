module
public import LogRank.Fractional.Domain.Shifts

/-!
# Filling a leaf of a margin decomposition

A covered point forces the specified set to have positive density.
Consequently a leaf with a small minority is almost entirely specified
whenever such a point exists. We also allow a small set of exceptions,
to be handled by a separate protocol on matching relations.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Finset Real Margin
open scoped Classical

def tolerance (r : ℕ) (α : ℝ) :=
  min (α/4) (200 * ((rankCap r α:ℝ) + 1)^2)⁻¹

lemma tolerance_pos (r : ℕ) {α : ℝ} (ha : 0 < α) : 0 < tolerance r α :=
  lt_min (by positivity) (by positivity)

lemma tolerance_le (r : ℕ) (α : ℝ) : tolerance r α ≤ α/4 := min_le_left _ _

lemma tolerance_holes {L : Type} [Fintype L] (T E : Finset L) {r : ℕ} {α : ℝ}
    (ht : (Tᶜ.card:ℝ) ≤ tolerance r α * Fintype.card L)
    (he : (E.card:ℝ) ≤ tolerance r α * Fintype.card L) :
    100 * (rankCap r α + 1)^2 * (T \ E)ᶜ.card ≤ Fintype.card L := by
  have hh : (T \ E)ᶜ ⊆ Tᶜ ∪ E := by
    intro x hx
    by_cases hm : x ∈ E
    · exact mem_union_right _ hm
    exact mem_union_left _ (mem_compl.mpr fun h => mem_compl.mp hx (mem_sdiff.mpr ⟨h,hm⟩))
  have hl : ((T \ E)ᶜ.card:ℝ) ≤ (Tᶜ.card:ℝ) + E.card :=
    by exact_mod_cast (card_le_card hh).trans (card_union_le _ _)
  let d := 200 * ((rankCap r α:ℝ)+1)^2
  have hd : 0 < d := by unfold d; positivity
  have hx : tolerance r α * Fintype.card L ≤ (Fintype.card L:ℝ) / d := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  have hy : ((T \ E)ᶜ.card:ℝ) ≤ 2 * Fintype.card L / d := by
    rw [mul_div_assoc]
    linarith only [hl,ht,he,hx]
  rw [le_div_iff₀ hd] at hy
  unfold d at hy
  have hz : 100 * ((rankCap r α:ℝ) + 1)^2 * (T \ E)ᶜ.card ≤ (Fintype.card L:ℝ) :=
    by linarith only [hy]
  exact_mod_cast hz

namespace Frame
variable {G L : Type} [Group G] [Group L] [Fintype G] [Fintype L]
variable {C : Frame G L} {A B Ω : Finset G} {E : Finset L} {α : ℝ} {r : ℕ}

theorem fill (f : G → Bool) (hr : 1 ≤ r) (hrk : rankOn (productMatrix f) A B ≤ r)
    (ho : Ω.Nonempty) (ha : 0 < α) (ha' : α ≤ 1)
    (hm : Minority (C.pull (productSet A B)) (tolerance r α))
    (he : (E.card:ℝ) ≤ tolerance r α * Fintype.card L)
    (hc : ∀ z ∈ C.pull (productSet A B), z ∉ E → C.Covered A B Ω α z) :
    ∃ g : L → Bool, (∀ z ∈ C.pull (productSet A B), z ∉ E → g z = f (C.eval z)) ∧
      (productMatrix g).rank ≤ 2 * rankCap r α := by
  let T := C.pull (productSet A B)
  let S := T \ E
  have hs (z : L) (hz : z ∈ S) := hc z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2
  by_cases hn : S.Nonempty
  · obtain ⟨z,hz⟩ := hn
    have hd := (hs z hz).density ho
    have ht : (Tᶜ.card:ℝ) ≤ tolerance r α * Fintype.card L := by
      refine hm.resolve_left (fun hh => ?_)
      have hα : tolerance r α < α := (tolerance_le _ _).trans_lt (by linarith only [ha])
      exact (mul_lt_mul_of_pos_right hα (card_pos_real L)).not_ge (hd.trans hh)
    obtain ⟨g,hg,hrg⟩ := sign_completion (fun z => f (C.eval z))
      (local_rank f hr hrk ho ha ha' hs) (tolerance_holes T E ht he)
    exact ⟨g,fun z h₁ h₂ => hg _ (mem_sdiff.mpr ⟨h₁,h₂⟩),hrg⟩
  refine ⟨fun _ => true,fun z h₁ h₂ => (hn ⟨z,mem_sdiff.mpr ⟨h₁,h₂⟩⟩).elim,?_⟩
  have hpos := rankCap_pos r α
  exact (TwoThirds.Factors.const (X := L) (Y := L) (sign true)).rank_le.trans (by omega)

end Frame
end LogRank.Fractional
